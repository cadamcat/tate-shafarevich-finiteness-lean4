-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Enlarge
public import OAI.NumberTheory.ShaAV.SF.Arch.Foil
import OAI.NumberTheory.ShaAV.SF.Arch.Clip

/- Modified from ShaFiniteness.Arch.Seed; see also credits in ShaFiniteness. -/

/-!
# Checking the seed and height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)
    (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M)

namespace Canvas

open Pas

include hm

variable {Y : F t.Cut} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)

include hy

set_option maxHeartbeats 4000000 in
lemma correlationV : 1 ≤ pair (clip Y (-C0) C0) (m.f u.base l.y) := by
  let X := c.photoV m l
  let Z := clip X (-C0) C0
  let Yc := clip Y (-C0) C0
  let F := m.f u.base l.y
  have hx := orbit_centerV (D := D) l
  have hb := c.prism_splitsV hm
  -- Pairing loss due to clipping depends only on variance 2, not
  -- on the (larger) variance of the full reading F.
  have mono : pair Z X ≤ pair Z F := by
    rw [pair_comm Z, pair_comm Z]
    unfold F
    rw [← (hb.fits_f u.base l.y).mix_const]
    refine hb.clip_mix_f t.rate_cut u.base (-C0) C0
      (fun _ => l.y.balanced) (fun v => hx.bin_balanced (D.lens v)) ?_
    intro v x y h
    simp only [binV, centerV, h]
  have law : displ 0 X = gaussianReal 0 2 := c.law_imageV hm hx
  have sz : size X ^ 2 = 2 := c.size_imageV hm hx
  have loss : 2 - pair Z X ≤ 1/2 := by
    nth_rw 1 [← sz, ← pair_self]
    refine (abs_le.mp (abs_pair_sub_left X Z X)).2.trans ?_
    refine (mul_le_mul (tail (show 0 < C0 by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := HeckeWeil.Money.NormLemma.qp_pos 99999999999999999999 0
                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                              have q5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                              have q6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                              have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
                                              have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q7
                                              have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q8
                                              have q10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                              have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
                                              have q12 := HeckeWeil.Money.Translate.r_lt _ C0 _ _ (HeckeWeil.Money.NormLemma.rr 0) q11
                                              have q14 := fun (q1 : ¬0 < C0) => have q13 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); (HeckeWeil.Money.badPair _ _ q2 q13 :)
                                              exact Classical.byContradiction q14)) law)
      (le_of_sq_le_sq (sz.trans_le (show (2:ℝ) ≤ 2 ^ 2 by norm_num)) (by norm_num))
      (size_nonneg _) (by positivity)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15999998)
                                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  have q4 := HeckeWeil.Money.payLeaf 120800 60400 (Real.log 1)
                                                  have q5 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q4
                                                  have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q5
                                                  have q7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q6
                                                  have q8 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 60400 _) q7 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                  have q9 := HeckeWeil.Money.payLeaf 0 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
                                                  have q10 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q9
                                                  have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))) _ q10
                                                  have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 181200 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q11
                                                  have q13 := HeckeWeil.Money.payLeaf 181200 60400 (Real.log 1)
                                                  have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q13
                                                  have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q14
                                                  have q16 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q15
                                                  have q17 := HeckeWeil.Money.payLeaf 0 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                  have q18 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))) _ q17
                                                  have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q18
                                                  have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q19
                                                  have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 241600 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q20
                                                  have q22 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q16 (HeckeWeil.Money.payNeg _ _ _ _ q21)
                                                  have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ q12 q22 (@HeckeWeil.Money.weakenEq _ _
                                                    (@HeckeWeil.Money.LogConst.ratLog 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
                                                  have q24 := HeckeWeil.Money.payLeaf 120800 120800 (Real.log 1)
                                                  have q25 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q24
                                                  have q26 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207842400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q25
                                                  have q27 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q26
                                                  have q28 := HeckeWeil.Money.payLeaf 155207721600 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1) _ q28
                                                  have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241600 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q29
                                                  have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q30
                                                  have q32 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q27 (HeckeWeil.Money.payNeg _ _ _ _ q31)
                                                  have q33 := HeckeWeil.Money.payLeaf 120800 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                  have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))) _ q33
                                                  have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q34
                                                  have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207842400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q35
                                                  have q37 := HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q36 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
                                                  have q38 := HeckeWeil.Money.payLeaf 155201198400 6644000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1) _ q38
                                                  have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q39
                                                  have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q40
                                                  have q42 := HeckeWeil.Money.payScale 60400 110 (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207842400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q41
                                                  have q43 := HeckeWeil.Money.payLeaf 0 60400 (Real.log (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))
                                                  have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q43
                                                  have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241600 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q44
                                                  have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q45
                                                  have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207842400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q46
                                                  have q48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))) _ q17
                                                  have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241600 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q48
                                                  have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q49
                                                  have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q50
                                                  have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q42 q47) q51 (@HeckeWeil.Money.flipEq _ _
                                                    (@HeckeWeil.Money.LogConst.splitLog 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 1 110 48148248609680896326399448564623182963452541205384704880998469889163970947265624 rfl))
                                                  have q53 := HeckeWeil.Money.payLeaf 0 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
                                                  have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1)) _ q53
                                                  have q55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q54
                                                  have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q55
                                                  have q57 := HeckeWeil.Money.payScale 60400 2 (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 0
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 120800
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) q56
                                                  have q58 := HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.sqrtLog _ (@HeckeWeil.Money.relax _ _
                                                    (@HeckeWeil.Money.NormLemma.qp_pos 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))
                                                  have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ q57 (@HeckeWeil.Money.payRight 60400 _ _ _ _ (@HeckeWeil.Money.payLeft 60400 _ _ _ _ q10)) q58
                                                  have q60 := HeckeWeil.Money.stepLL _ _ _ q37 (HeckeWeil.Money.stepLL _ _ _ q52 q59)
                                                  have q61 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q8 q23) q60
                                                  have q62 := HeckeWeil.Money.payLeaf 0 120800 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))
                                                  have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q62
                                                  have q64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241600 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))) _ q63
                                                  have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201198400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 0
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q64
                                                  have q66 := HeckeWeil.Money.payLeaf 155201198400 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1) _ q66
                                                  have q68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 0
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q67
                                                  have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q68
                                                  have q70 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q69 (@HeckeWeil.Money.payLeft 120800 _ _ _ _ (@HeckeWeil.Money.payRight 120800 _ _ _ _ q54))
                                                  have q71 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
                                                  have q72 := HeckeWeil.Money.Translate.rdiv 16000000 (C0 ^ 6 :)
                                                  have q73 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                  have q74 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                  have q75 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                  have q76 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                  have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ q74 (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76)
                                                  have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q77
                                                  have q79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q78
                                                  have q80 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                  have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q79 q80)
                                                  have q82 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q81 (HeckeWeil.Money.NormLemma.qp_nat 5)
                                                  have q83 := HeckeWeil.Money.NormLemma.tr _ _ _ q82 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 5)
                                                    (@HeckeWeil.Money.NormLemma.qp_pow 99999999999999999999 0 6 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl))
                                                  have q84 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (OfScientific.ofScientific 1 false 20) (Nat.cast 6)) _ (HeckeWeil.Money.Translate.rpowN C0 6) q83
                                                  have q85 := HeckeWeil.Money.NormLemma.qp_inv 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                  have q86 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q84) q85
                                                  have q87 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 15999999) q86
                                                  have q88 := HeckeWeil.Money.NormLemma.qp_mul 15999999 0 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 rfl
                                                  have q89 := HeckeWeil.Money.NormLemma.tr _ _ _ q72 (HeckeWeil.Money.NormLemma.tr _ _ _ q87 q88)
                                                  have q90 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q89) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                  have q91 := HeckeWeil.Money.NormLemma.tr _ _ _ q90 (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                                  have q92 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                  have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ q92 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                  have q94 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q93
                                                  have q95 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                  have q96 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q94 q95)
                                                  have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 155201319200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 107574304388 1)
                                                  have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q100
                                                  have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q101
                                                  have q103 := HeckeWeil.Money.payScale 15520748 6931 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 155201319200 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155201319200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) 1 q102
                                                  have q104 := HeckeWeil.Money.payLeaf 155201319200 155207480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q104
                                                  have q106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q105
                                                  have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q106
                                                  have q108 := HeckeWeil.Money.payScale 15520748 10000 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 155201319200 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 310408799200
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q107
                                                  have q109 := HeckeWeil.Money.payLt _ _ _ _ _ _ q103 q108 HeckeWeil.Money.LogConst.lower
                                                  have q111 := HeckeWeil.Money.payLeaf 155223709200 155185090000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q111
                                                  have q113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q112
                                                  have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q113
                                                  have q115 := HeckeWeil.Money.payScale 15518509 10000 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 155223709200 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 310408799200
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q114
                                                  have q116 := HeckeWeil.Money.payScale 15518509 6932 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 155223709200 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155223709200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) 1 (@HeckeWeil.Money.payLeft 107574304388 _ _ _ _
                                                    (@HeckeWeil.Money.payLeft 107574304388 _ _ _ _ (@HeckeWeil.Money.payLeft 107574304388 _ _ _ _ (HeckeWeil.Money.payLeaf 0 107574304388 1))))
                                                  have q117 := HeckeWeil.Money.payLt _ _ _ _ _ _ q115 q116 HeckeWeil.Money.LogConst.upper
                                                  have q118 := HeckeWeil.Money.payLeaf 155207721600 15987600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1) _ q118
                                                  have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q119
                                                  have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))) _ q120
                                                  have q122 := HeckeWeil.Money.payScale 400 39969 (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155223709200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q121
                                                  have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q43
                                                  have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241600 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q123
                                                  have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q124
                                                  have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q125
                                                  have q127 := HeckeWeil.Money.payScale 400 151 (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))))))
                                                    (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800
                                                    (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 60400
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 241600
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))))) (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)) q126
                                                  have q128 := HeckeWeil.Money.LogConst.powBound 1 48148248609680896326399448564623182963452541205384704880998469889163970947265624 39969 151 rfl
                                                  have q129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0))) _ q33
                                                  have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0 * √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q129
                                                  have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q130
                                                  have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120800 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + (HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 60400 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 48148248609680896326399448564623182963452541205384704880998469889163970947265624 0)))) _ q63
                                                  have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 107574304388 1 + HeckeWeil.Money.scale 155207721600 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 120800 (Real.log 1) + HeckeWeil.Money.scale 120800
                                                    (Real.log √(HeckeWeil.Money.NormLemma.qp 0 62499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q132
                                                  have q138 := fun (q1 : (¬√(16000000 / C0 ^ 6) * 2 ≤ 1 / 2 :)) => have q97 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q91 q96) q1 :);
                                                    have q98 := (HeckeWeil.Money.stepLT _ _ _ q71 (HeckeWeil.Money.refuteLe _ _ q97) :); have q99 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q98) :);
                                                    have q110 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q70 q99) q109 :); have q134 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
                                                    (HeckeWeil.Money.refuteLe _ _ q97) :); have q135 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q127 q128) (HeckeWeil.Money.payLt _ _ _ _ _ _ q131 q133 q134) :);
                                                    have q136 := (HeckeWeil.Money.stepTT _ _ _ q110 (HeckeWeil.Money.stepTT _ _ _ q117 q135) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q61 q136) :)
                                                  exact Classical.byContradiction q138))
  -- The small construction error absorbs even the full variance.
  have sizeF : size F ≤ u.Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [m.size_f_sq u.base l.y.balanced, t.rate_cut, ← ParamV.g]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast u.Y
     have q3 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q4 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q5 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q3 q4)
     let q6 := Real.log (Nat.cast (Param.r u.base))
     have q7 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
     have q8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ q7
     have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q8
     have q10 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
     have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ q10
     have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q11
     have q13 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q14 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
     have q16 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q14 q15) (Param.r_eq u.base)
     have q17 := HeckeWeil.Money.DB.logPosLe _ _ q13 (HeckeWeil.Money.flipEq _ _ q16)
     have q18 := HeckeWeil.Money.payLe _ _ _ _ _ _ q12 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q17
     have q19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q12 q5) q18
     let q21 := q6⁻¹
     have q25 := fun (q20 : q21 < 0) => have q24 := (fun (q22 : 0 ≤ q6) => have q23 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q6) q22 :); (HeckeWeil.Money.absurdLe _ _ q23 q20 :) :); (HeckeWeil.Money.refuteLe _ _ q24 :)
     let q27 := q21 * g u
     have q32 := fun (q26 : 0 < q27) (q28 : g u ≤ 0) => have q31 := (fun (q29 : 0 ≤ q21) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q29 q28) q26 :); (HeckeWeil.Money.refuteLe _ _ q31 :)
     have q33 := HeckeWeil.Money.Translate.rdiv (g u) (Param.h u.base)
     have q34 := HeckeWeil.Money.NormLemma.tr _ (g u * q21) _ q33 (HeckeWeil.Money.NormLemma.ticomm (g u) q21)
     have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q34
     have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ q35 (HeckeWeil.Money.NormLemma.ti1' q27)
     have q37 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ q37 (HeckeWeil.Money.NormLemma.rpnat q2 1)
     have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 2) q38
     let q43 := Real.log (q2 ^ 2)
     let q44 := Real.log q27
     let q46 := Real.log q21
     let q48 := Real.log (Nat.cast (steps u))
     let q49 := Real.log q2
     let q51 := Nat.cast (steps u) * q6
     let q58 := Real.log q6
     let q61 := HeckeWeil.Money.scale 1 q43
     let q62 := HeckeWeil.Money.scale 1 q58
     have q63 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeaf 0 2 q49)
     have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q61 _ q63)
     let q65 := HeckeWeil.Money.scale 1 q46
     let q66 := HeckeWeil.Money.scale 1 q44 + HeckeWeil.Money.scale 1 (Real.log (g u))
     let q67 := q65 + q66
     let q68 := Real.log q51
     let q69 := HeckeWeil.Money.scale 1 q68
     let q70 := q69 + (HeckeWeil.Money.scale 1 q48 + HeckeWeil.Money.scale 1 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q71 := q67 + q70
     let q72 := HeckeWeil.Money.scale 0 q49 + q62
     have q73 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q61 + q72) + q71) (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q61 + (HeckeWeil.Money.scale 2 q49 + q62)) + q71) q49 (HeckeWeil.Money.payLeft _ _ _ q71 _ q64)
     have q74 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeaf 1 1 q43)
     have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q74
     let q77 := HeckeWeil.Money.scale 2 q43 + q72
     let q78 := HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77
     have q79 := HeckeWeil.Money.payRight _ _ _ q78 _ (@HeckeWeil.Money.payLeft 1 _ q67 q70 q46 (@HeckeWeil.Money.payLeft 1 _ q65 q66 q46 (@HeckeWeil.Money.payLeaf 0 1 q46)))
     have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q49) _ (HeckeWeil.Money.payLeaf 0 1 q58)
     have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q43) _ q80
     have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q81
     let q83 := HeckeWeil.Money.scale 0 q46 + q66
     let q84 := q83 + q70
     have q85 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q82)
     let q87 := HeckeWeil.Money.scale 2 q43 + (HeckeWeil.Money.scale 0 q49 + HeckeWeil.Money.scale 0 q58)
     have q88 := HeckeWeil.Money.payLeaf 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q88
     have q90 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q89)
     let q91 := HeckeWeil.Money.scale 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q87
     let q92 := q91 + q84
     have q93 := HeckeWeil.Money.payScale 1 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q92
       (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q87 + q84) 1 q90
     have q94 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
     have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q95
     have q97 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q96)
     have q98 := HeckeWeil.Money.payScale 1 1 q92 (HeckeWeil.Money.scale 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 2
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q87 + q84) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q97
     have q101 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q48) _ q101
     have q103 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q102)
     let q105 := q69 + (HeckeWeil.Money.scale 1 q48 + HeckeWeil.Money.scale 2 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     have q106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (g u))) _ (HeckeWeil.Money.payLeaf 0 1 q44)
     have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q46) _ q106
     have q108 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q107)
     have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q44 + HeckeWeil.Money.scale 1 (Real.log (g u))) _ (HeckeWeil.Money.payLeaf 0 1 q46)
     have q110 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q105 _ q109)
     have q111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q44) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log (g u)))
     have q112 := HeckeWeil.Money.payLeft _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q111)
     have q113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q110 (HeckeWeil.Money.payRight _ _ _ q91 _ q112)
     let q115 := q65 + (HeckeWeil.Money.scale 0 q44 + HeckeWeil.Money.scale 2 (Real.log (g u)))
     have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q48 + HeckeWeil.Money.scale 2 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1 q68)
     have q117 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q116)
     let q118 := HeckeWeil.Money.scale 0 q68
     have q119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 1 1 q48)
     have q120 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q119)
     have q121 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q91 _ q120) (@HeckeWeil.Money.payLeft 1 q91 _ _ q58 (@HeckeWeil.Money.payRight 1 q87 q77 _ q58 q81))
     let q124 := q115 + (q118 + (HeckeWeil.Money.scale 2 q48 + HeckeWeil.Money.scale 2 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
     have q125 := HeckeWeil.Money.payLeaf 0 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q125
     have q127 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q126)
     let q128 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q124
     have q129 := HeckeWeil.Money.payScale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6931 q128
       (HeckeWeil.Money.scale 69310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q124) 1 q127
     have q130 := HeckeWeil.Money.payLeaf 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q130
     have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q131
     have q133 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q132)
     have q134 := HeckeWeil.Money.payScale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q128 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q77 + q124) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q133
     have q135 := HeckeWeil.Money.payLeaf 0 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q135
     have q137 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q136)
     have q138 := HeckeWeil.Money.payScale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q128 (q78 + q124) 1 q137
     have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q48) _ q101
     have q140 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q139)
     have q141 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeaf 0 1 q49)
     have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q43) _ q141
     have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q142
     let q144 := q118 + (HeckeWeil.Money.scale 2 q48 + HeckeWeil.Money.scale 1 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q145 := q115 + q144
     let q149 := HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q61 + (HeckeWeil.Money.scale 1 q49 + q62))
     have q150 := HeckeWeil.Money.payRight _ _ _ q149 _ (@HeckeWeil.Money.payLeft 1 q115 _ q144 q44 (@HeckeWeil.Money.payRight 1 _ _ q65 q44 (@HeckeWeil.Money.payLeft 1 _ _ _ q44 (HeckeWeil.Money.payLeaf 0 1 q44))))
     have q152 := HeckeWeil.Money.payRight _ _ _ q149 _ (@HeckeWeil.Money.payLeft 1 q67 _ q144 _ (@HeckeWeil.Money.payRight 1 q66 _ q65 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (HeckeWeil.Money.payLeaf 1 1 (Real.log (g u))))))
     have q154 := HeckeWeil.Money.payRight _ _ _ q149 _ (@HeckeWeil.Money.payRight 1 q70 _ q67 q48 (@HeckeWeil.Money.payRight 1 _ _ q69 q48 (@HeckeWeil.Money.payLeft 1 _ _ _ q48 (HeckeWeil.Money.payLeaf 1 1 q48))))
     have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 69320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1 _ _ q61 q49 (@HeckeWeil.Money.payLeft 1 _ _ q62 q49 (@HeckeWeil.Money.payLeaf 1 1 q49)))
     have q160 := fun (q42 : q43 < q44) (q45 : q44 = q46 + Real.log (g u)) (q47 : q48 ≤ q49) (q50 : g u ≤ q51) (q52 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q49) (q53 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q54 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q55 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q56 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q57 : q46 = -q58) (q59 : q43 = HeckeWeil.Money.scale 2 q49) => have q76 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q73 (HeckeWeil.Money.payLeft _ _ _ q71 _ q75) (HeckeWeil.Money.flipEq _ _ q59) :);
       have q86 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q79 q85 (HeckeWeil.Money.weakenEq _ _ q57) :); have q99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q98 (@HeckeWeil.Money.flipEq _ _ q56) :); have q100 := (HeckeWeil.Money.stepLL _ _ _ q76
       (HeckeWeil.Money.stepLL _ _ _ q86 q99) :); have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q97 (HeckeWeil.Money.payRight _ _ _ q91 _ q103) (@HeckeWeil.Money.flipEq _ _ q55) :);
       have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q113 (@HeckeWeil.Money.weakenEq q44 _ q45) :); have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q78 _ q140)
       (HeckeWeil.Money.payLeft _ _ _ q145 _ q143) q52 :); have q147 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q134 q138 q53) q146 :); have q148 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q129 q134 q54) q147 :); have q151 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q145 q43 (@HeckeWeil.Money.payRight 1 _ _ _ q43 (@HeckeWeil.Money.payLeft 1 q61 _ _ q43
       (HeckeWeil.Money.payLeaf 1 1 q43)))) q150 q42 :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q154 (HeckeWeil.Money.payLeft _ _ _ q71 _ q155) q47 :); have q159 := (fun (q60 : 0 < g u) =>
       have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q121 (@HeckeWeil.Money.weakenEq q68 _ (@HeckeWeil.Money.DB.mulLogP _ q6 (@HeckeWeil.Money.stepTL _ _ q51 q60 q50))) :); have q123 := (HeckeWeil.Money.stepLL _ _ _ q104
       (HeckeWeil.Money.stepLL _ _ _ q114 q122) :); have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q152 (@HeckeWeil.Money.payRight 1 _ _ q149 q68 (@HeckeWeil.Money.payRight 1 q144 _ q67 q68 (@HeckeWeil.Money.payLeft 1 q118 q69 _ q68
       (HeckeWeil.Money.payLeaf 0 1 q68)))) (HeckeWeil.Money.DB.logPosLe _ _ q60 q50) :); have q157 := (HeckeWeil.Money.stepTL _ _ _ q151 (HeckeWeil.Money.stepLL _ _ _ q153 q156) :); have q158 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q100 q123) (HeckeWeil.Money.stepTT _ _ _ q148 q157) :); (HeckeWeil.Money.crash _ q158 :) :); (HeckeWeil.Money.refuteLt _ _ q159 :)
     have q161 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q163 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q162
     have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ q163 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q165 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q164
     have q166 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q165) (HeckeWeil.Money.NormLemma.rr q2)
     have q167 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q166 (y_big u))
     have q169 := HeckeWeil.Money.NormLemma.rr (Nat.cast (steps u))
     have q170 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) q169
     have q171 := HeckeWeil.Money.Translate.yes _ _ q170 (And.left (steps_bounds u))
     have q172 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q171
     have q173 := HeckeWeil.Money.Translate.n_le _ _ _ _ q169 (HeckeWeil.Money.NormLemma.rr q2)
     have q174 := HeckeWeil.Money.Translate.yes _ _ q173 (And.right (steps_bounds u))
     have q175 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ)
       (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 q6)
     have q179 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) q6 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1)
       (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
     have q188 := fun (q180 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q181 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q183 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q180 :);
       have q184 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q181 :); have q187 := (fun (q182 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q185 := (HeckeWeil.Money.stepTL _ _ _ q184
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q182) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q183 q185) :) :); (HeckeWeil.Money.refuteLe _ _ q187 :)
     have q189 := HeckeWeil.Money.protectCut _ q188 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q190 := Real.exp_pos (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q191 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q165) (@HeckeWeil.Money.NormLemma.rr _)) (Param.t_big u.base)
     have q192 := HeckeWeil.Money.DB.mulPP _ _ q189 (HeckeWeil.Money.stepTL _ _ _ q190 q191)
     have q195 := fun (q1 : (¬1 * (g u / Param.h u.base) ≤ q2 ^ 2 :)) => have q40 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q36 q39) q1 :); have q41 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.DB.evenNN q2 1) (HeckeWeil.Money.refuteLe _ _ q40) :); have q168 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 2 q167) (HeckeWeil.Money.refuteLe _ _ q40) :);
       have q176 := (HeckeWeil.Money.protectCut _ q160 q168 (HeckeWeil.Money.DB.mulLogP _ _ q41) (HeckeWeil.Money.DB.logPosLe _ _ q172 q174) (HeckeWeil.Money.weakenEq _ q51 (g_eq u)) (@HeckeWeil.Money.DB.logPosLe _ q2 (@Real.exp_pos _)
       (HeckeWeil.Money.Translate.yes _ _ q166 (y_big u))) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower (@Real.log_exp _) q175 (Real.log_inv q6) (HeckeWeil.Money.DB.powLog q2 2) :);
       have q177 := (HeckeWeil.Money.protectCut _ q25 (HeckeWeil.Money.protectCut _ q32 q41 q176) :); have q193 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q178 q179 q177)
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q179 q9 q192) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q19 q193) :)
     exact Classical.byContradiction q195)
  have err : pair Z F - pair Yc F ≤ 1/2 := by
    refine (abs_le.mp (abs_pair_sub_left Z Yc F)).2.trans ?_
    refine (mul_le_mul ((dist_clip_le ..).trans hy) sizeF
      (size_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                           let q3 := Real.log (Nat.cast (Param.r u.base))
                           let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                           let q5 := HeckeWeil.Money.scale 1 q4
                           let q6 : ℝ := Nat.cast u.base.t
                           let q7 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))
                           let q8 := HeckeWeil.Money.scale 0 q3 + q5 + q7
                           have q9 := HeckeWeil.Money.payScale 1 100 q8 (HeckeWeil.Money.scale 100 q3 + q5 + q7) q3 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                           have q10 := HeckeWeil.Money.payScale 1 1 q8 (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4 + q7) q4 (@HeckeWeil.Money.payLeft 1 _ _ q7 q4 (@HeckeWeil.Money.payRight 1 q5 _ _ q4
                             (@HeckeWeil.Money.payLeaf 1 1 q4)))
                           have q11 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                           have q12 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpLog _ q6 _ (@HeckeWeil.Money.NormLemma.ticomm q6 _) (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                           have q13 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)
                           have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)) :) _ q13
                           have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4) _ q14
                           have q16 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6) :)
                           have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6)) _ q16
                           have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 2 q4) _ q17
                           have q19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q10 q11) (HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q18 q12)
                           have q20 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                           have q21 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                           have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
                             (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
                           have q23 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q21 q22) (Param.r_eq u.base)
                           have q24 := HeckeWeil.Money.DB.logPosLe _ _ q20 (HeckeWeil.Money.flipEq _ _ q23)
                           have q25 := HeckeWeil.Money.payLe _ _ _ _ _ _ q18 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3))) q24
                           let q27 := q4 ^ HeckeWeil.Money.NormLemma.qp 0 2
                           have q31 := fun (q26 : q27 < 0) => have q30 := (fun (q28 : 0 ≤ q4) => have q29 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 2) q28 :); (HeckeWeil.Money.absurdLe _ _ q29 q26 :) :);
                             (HeckeWeil.Money.refuteLe _ _ q30 :)
                           let q33 := q27⁻¹
                           have q37 := fun (q32 : q33 < 0) => have q36 := (fun (q34 : 0 ≤ q27) => have q35 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q27) q34 :); (HeckeWeil.Money.absurdLe _ _ q35 q32 :) :);
                             (HeckeWeil.Money.refuteLe _ _ q36 :)
                           have q42 := fun (q38 : HeckeWeil.Money.NormLemma.qp 3 0 * q33 < 0) => have q41 := (fun (q39 : 0 ≤ q33) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q33 _
                             (@HeckeWeil.Money.DB.scaleSame 3 0 q33) q39) q38 :); (HeckeWeil.Money.refuteLe _ _ q41 :)
                           have q43 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                           have q44 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                           have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ q44 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                           have q46 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q45
                           have q47 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                           have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q46 q47)
                           have q49 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q48
                           have q50 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q49)
                           have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ q50 (HeckeWeil.Money.NormLemma.ti1' q33)
                           have q52 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q3 * 100) (1 / 3)))) _ q43 q51
                           have q53 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q52
                           have q54 := HeckeWeil.Money.Translate.r_le _ (4 * seedErrV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q53
                           have q57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                           have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)) :) _ q57
                           have q59 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q3 + q5 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log
                             (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))) :)
                           have q69 := fun (q61 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : HeckeWeil.Money.scale 10000 (Real.log
                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q64 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q61 :);
                             have q65 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                             (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q62 :); have q68 := (fun (q63 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                             have q66 := (HeckeWeil.Money.stepTL _ _ _ q65 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                             (@HeckeWeil.Money.payZero 10000 _) q63) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q64 q66) :) :); (HeckeWeil.Money.refuteLe _ _ q68 :)
                           have q70 := HeckeWeil.Money.protectCut _ q69 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                           have q71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                           have q73 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q72
                           have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ q73 (@HeckeWeil.Money.NormLemma.ti1' _)
                           have q75 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q74
                           have q76 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q75) (HeckeWeil.Money.NormLemma.rr q6)
                           have q77 := HeckeWeil.Money.Translate.yes _ _ q76 (Param.t_big u.base)
                           have q78 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q77
                           have q79 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q3 + q5 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6) + HeckeWeil.Money.scale 100 (Real.log
                             (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6))) :)
                           have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q3 + q5) _ q14
                           have q81 := HeckeWeil.Money.payLt _ _ _ _ _ _ q79 q80 (HeckeWeil.Money.DB.mulPP _ _ q70 q78)
                           have q84 := fun (q1 : ¬0 ≤ 4 * seedErrV u) => have q55 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q54 q1) :); have q56 := (HeckeWeil.Money.protectCut _ q37
                             (HeckeWeil.Money.protectCut _ q42 q55) :); have q60 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q58 q59 (HeckeWeil.Money.protectCut _ q31 q56) :); have q82 := (HeckeWeil.Money.stepLT _ _ _ q25
                             (HeckeWeil.Money.stepTT _ _ _ q60 q81) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q19 q82) :)
                           exact Classical.byContradiction q84))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                             let q3 : ℝ := Nat.cast u.Y
                                                                             let q4 := 4 * seedErrV u * q3
                                                                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q6 := Real.log (Nat.cast (Param.r u.base))
                                                                             have q7 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                               (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                             have q17 := fun (q8 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q9 : HeckeWeil.Money.scale 10000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                               (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _)))
                                                                               (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :);
                                                                               have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :); have q16 := (fun (q10 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                               have q14 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q13 q10 :); have q15 := (HeckeWeil.Money.stepTT _ _ _ q11 (HeckeWeil.Money.stepTT _ _ _ q12 q14) :);
                                                                               (HeckeWeil.Money.crash _ q15 :) :); (HeckeWeil.Money.refuteLt _ _ q16 :)
                                                                             have q18 := HeckeWeil.Money.protectCut _ q17 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                             have q19 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                               (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18
                                                                             have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                             have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                               (@HeckeWeil.Money.NormLemma.rpnat _ 99)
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
                                                                             have q42 := fun (q29 : q30 = q31) (q32 : q30 ≤ q6) => have q38 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q37 (HeckeWeil.Money.flipEq _ _ q29) :); have q41 := (fun
                                                                               (q33 : q6 < q31) => have q39 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q30 q6 q37 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
                                                                               (@HeckeWeil.Money.payLeaf 1 1 q6)) q32) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q31 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
                                                                               (@HeckeWeil.Money.payLeaf 1 1 q6)) q35 q33) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q38 q39) :) :); (HeckeWeil.Money.refuteLt _ _ q41 :)
                                                                             have q43 := HeckeWeil.Money.NormLemma.ticomm q25 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q44 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                             have q45 := HeckeWeil.Money.DB.rpPos _ q25 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                             have q46 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                             have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                               (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q25 q25 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q25)))
                                                                             have q48 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q46 q47) (Param.r_eq u.base)
                                                                             have q49 := HeckeWeil.Money.DB.logPosLe _ _ q45 (HeckeWeil.Money.flipEq _ _ q48)
                                                                             have q50 := HeckeWeil.Money.protectCut _ q42 (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) q49
                                                                             have q51 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.DB.mulPP _ _ q19 q28) q50
                                                                             let q53 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
                                                                             have q57 := fun (q52 : q53 ≤ 0) => have q56 := (fun (q54 : 0 < q6) => have q55 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q6) q54 :);
                                                                               (HeckeWeil.Money.absurdLt _ _ q55 q52 :) :); (HeckeWeil.Money.refuteLt _ _ q56 :)
                                                                             let q59 := HeckeWeil.Money.scale 1 q53
                                                                             let q60 := HeckeWeil.Money.scale 100 q6
                                                                             let q64 := q53 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                                             let q66 := q64⁻¹
                                                                             let q67 := q3 * q66
                                                                             let q68 := Real.log q67
                                                                             let q69 := Real.log q3
                                                                             let q70 := Real.log q66
                                                                             let q73 := HeckeWeil.Money.NormLemma.qp 3 0 * q67
                                                                             let q74 := Real.log q73
                                                                             let q77 := Real.log (q25 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                                             let q79 := Real.log q25
                                                                             let q92 := Real.log q64
                                                                             let q96 := Real.log q53
                                                                             let q97 := HeckeWeil.Money.scale 40960000 q96
                                                                             let q98 := q97 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                             let q99 := HeckeWeil.Money.scale 122880000 q68
                                                                             have q100 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeaf 0 122880000 q70)
                                                                             have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 q92) _ q100
                                                                             let q102 := HeckeWeil.Money.scale 40960000 (Real.log q6)
                                                                             let q103 := HeckeWeil.Money.scale 163840000 (Real.log 1) + q102
                                                                             let q104 := HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q103
                                                                             let q105 := HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q104
                                                                             have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q101)
                                                                             let q107 := HeckeWeil.Money.scale 122880000 q74
                                                                             let q108 := HeckeWeil.Money.scale 4096000000000000 q69 + q107
                                                                             let q109 := Real.log q31
                                                                             let q110 := HeckeWeil.Money.scale 40960000 q109
                                                                             let q111 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q110
                                                                             let q112 := HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q111
                                                                             let q113 := q108 + q112
                                                                             let q114 := HeckeWeil.Money.scale 40960000 q79 + HeckeWeil.Money.scale 4096000000000000 q77
                                                                             let q115 := q114 + (HeckeWeil.Money.scale 4095999877120000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                             let q116 := q113 + q115
                                                                             have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q70 + q99) _ (HeckeWeil.Money.payLeaf 0 122880000 q92)
                                                                             have q118 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q117)
                                                                             have q119 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q118)
                                                                             let q121 := HeckeWeil.Money.scale 0 q92
                                                                             let q122 := q121 + (HeckeWeil.Money.scale 0 q70 + q99)
                                                                             let q123 := q98 + q122
                                                                             have q124 := HeckeWeil.Money.payLeaf 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 40959998771200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                             have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q124
                                                                             have q126 := HeckeWeil.Money.payLeft _ _ _ q123 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q125)
                                                                             let q127 := HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q104 + q123
                                                                             let q128 := q127 + q116
                                                                             have q129 := HeckeWeil.Money.payScale 4095999877120000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q128
                                                                               (q105 + q123 + q116) 1 (HeckeWeil.Money.payLeft _ _ _ q116 _ q126)
                                                                             have q130 := HeckeWeil.Money.payLeaf 4095999877120000 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                             have q131 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1) _ q130
                                                                             have q132 := HeckeWeil.Money.payLeft _ _ _ q123 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q131)
                                                                             have q133 := HeckeWeil.Money.payScale 4095999877120000 1 q128
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 8191999754240000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q104 + q123 + q116)
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                               (HeckeWeil.Money.payLeft _ _ _ q116 _ q132)
                                                                             have q135 := HeckeWeil.Money.payLeaf 4095999877120000 4095999877120000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                             have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q135
                                                                             have q137 := HeckeWeil.Money.payRight _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q136)
                                                                             have q139 := HeckeWeil.Money.payLeaf 163840000 81920000 (Real.log 1)
                                                                             have q140 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q139)
                                                                             have q141 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q140
                                                                             let q142 := q113 + (q114 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                                             have q143 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q141)
                                                                             have q145 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log 1)
                                                                             have q146 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q145)
                                                                             have q147 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q146
                                                                             have q148 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q147)
                                                                             have q149 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000 122880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log 1) + q102) _ q149
                                                                             have q151 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q150
                                                                             have q152 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q151)
                                                                             have q153 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q148 (HeckeWeil.Money.payNeg _ _ _ _ q152)
                                                                             have q154 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                                             have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q154
                                                                             have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
                                                                             have q157 := HeckeWeil.Money.payRight _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q156)
                                                                             let q158 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q102
                                                                             let q159 := HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q158) + q123
                                                                             let q163 := q114 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                             have q164 := HeckeWeil.Money.payLeft _ _ _ q163 _ (@HeckeWeil.Money.payRight 81920000 _ q112 q108 _ (@HeckeWeil.Money.payLeft 81920000 _ _ q111 _
                                                                               (@HeckeWeil.Money.payLeaf 40960000 81920000 _)))
                                                                             have q165 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000 163840000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q166 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q158 _ q165)
                                                                             let q167 := q108 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q111) + q163
                                                                             have q168 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q166)
                                                                             have q169 := HeckeWeil.Money.payScale 81920000 2 (q159 + q167)
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q158) + q123 + q167) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q168
                                                                             have q170 := HeckeWeil.Money.payLeaf 122880000 81920000 (Real.log 1)
                                                                             have q171 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q170)
                                                                             have q172 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q171
                                                                             have q173 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q172)
                                                                             have q175 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                             have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q175
                                                                             have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q176
                                                                             let q178 := q108 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q111)
                                                                             have q179 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q177)
                                                                             let q180 := HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 204800000 (Real.log 1) + q102))
                                                                             let q181 := q180 + q123
                                                                             let q182 := q178 + (q114 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                                             have q183 := HeckeWeil.Money.payScale 40960000 1 (q181 + q182) (q181 + (q178 + q163)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                               (HeckeWeil.Money.payRight _ _ _ q181 _ q179)
                                                                             have q184 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                             have q185 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q184)
                                                                             have q186 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q185)
                                                                             have q187 := HeckeWeil.Money.payRight _ _ _ q180 _ (@HeckeWeil.Money.payLeft 40960000 q98 _ q122 _ (@HeckeWeil.Money.payRight 40960000 _ _ q97 _
                                                                               (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                                             have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q79) _ (HeckeWeil.Money.payLeaf 0 4096000000000000 q77)
                                                                             have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q189
                                                                             let q191 := q97 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                             let q192 := q180 + (q191 + q122)
                                                                             have q193 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q190)
                                                                             let q194 := HeckeWeil.Money.scale 0 q77
                                                                             let q195 := HeckeWeil.Money.scale 40960000 q79 + q194
                                                                             let q196 := q195 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                             let q197 := q192 + (q178 + q196)
                                                                             have q198 := HeckeWeil.Money.payScale 40960000 100000000 q197 (q192 + q182) q77 q193
                                                                             have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _
                                                                               (@HeckeWeil.Money.payLeft 40960000 _ _ q194 q79 (@HeckeWeil.Money.payLeaf 40960000 40960000 q79))
                                                                             have q200 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q178 _ q199)
                                                                             let q201 := HeckeWeil.Money.scale 81920000 q79 + q194 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                             have q202 := HeckeWeil.Money.payScale 40960000 1 q197 (q192 + (q178 + q201)) q79 q200
                                                                             have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000 q69) _ (HeckeWeil.Money.payLeaf 0 122880000 q74)
                                                                             have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + q111) _ q204
                                                                             have q206 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q205)
                                                                             have q207 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                             let q208 := HeckeWeil.Money.scale 0 q74
                                                                             have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000 q69 + q208) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q207)
                                                                             have q210 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q209)
                                                                             have q211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q70) _ (HeckeWeil.Money.payLeaf 122880000 122880000 q68)
                                                                             have q212 := HeckeWeil.Money.payRight _ _ _ q191 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q211)
                                                                             have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000 q69 + q208 + q112 + q201) _ (HeckeWeil.Money.payRight _ _ _ q180 _ q212)
                                                                             have q215 := HeckeWeil.Money.payLeft _ _ _ q201 _ (@HeckeWeil.Money.payLeft 122880000 _ _ q112 q69 (@HeckeWeil.Money.payLeft 122880000 _ _ q208 q69
                                                                               (@HeckeWeil.Money.payLeaf 4096000000000000 122880000 q69)))
                                                                             let q216 := HeckeWeil.Money.scale 4096000122880000 q69 + q208
                                                                             let q217 := q216 + q112
                                                                             let q218 := q217 + q201
                                                                             have q219 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payRight 122880000 _ _ q180 q70 (@HeckeWeil.Money.payRight 122880000 q122 _ q191 q70
                                                                               (@HeckeWeil.Money.payRight 122880000 _ _ q121 q70 q100)))
                                                                             have q220 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q192 _ q215) q219
                                                                             let q224 := HeckeWeil.Money.scale 122880000 q70 + q99
                                                                             let q225 := q121 + q224
                                                                             have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                               (HeckeWeil.Money.payLeaf 0 40960000 q96)
                                                                             have q227 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q226)
                                                                             let q228 := HeckeWeil.Money.scale 0 q96 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                             let q229 := q180 + (q228 + q225) + q218
                                                                             have q230 := HeckeWeil.Money.payScale 40960000 1 q229 (q180 + (q191 + q225) + q218) q96 (HeckeWeil.Money.payLeft _ _ _ q218 _ q227)
                                                                             have q231 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payRight 122880000 _ _ q180 q92 (@HeckeWeil.Money.payRight 122880000 q225 _ q228 q92
                                                                               (@HeckeWeil.Money.payLeft 122880000 q121 _ q224 q92 (HeckeWeil.Money.payLeaf 0 122880000 q92))))
                                                                             let q232 := HeckeWeil.Money.scale 122880000 q92 + q224
                                                                             let q233 := q228 + q232
                                                                             have q234 := HeckeWeil.Money.payScale 40960000 3 q229 (q180 + q233 + q218) q92 q231
                                                                             let q236 := HeckeWeil.Money.scale 204800000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log q6)
                                                                             let q237 := HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236
                                                                             let q238 := HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q237
                                                                             have q239 := HeckeWeil.Money.payRight _ _ _ q238 _ (@HeckeWeil.Money.payLeft 40960000 _ q228 q232 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _
                                                                               (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                                             have q240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log q6))
                                                                             have q241 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ q240
                                                                             have q242 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q241
                                                                             have q243 := HeckeWeil.Money.payLeft _ _ _ q218 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q242)
                                                                             have q244 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q239) q243
                                                                             have q245 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payRight 40960000 _ _ q238 q96 (@HeckeWeil.Money.payLeft 40960000 _ q98 q232 q96
                                                                               (@HeckeWeil.Money.payLeft 40960000 _ q97 _ q96 (HeckeWeil.Money.payLeaf 0 40960000 q96))))
                                                                             have q252 := fun (q246 : 0 < q64) (q247 : 0 < HeckeWeil.Money.NormLemma.qp 0 2) (q248 : 0 ≤ q53) => have q251 := (fun (q249 : q53 ≤ 0) =>
                                                                               HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q247 q248 q249) q246 :); (HeckeWeil.Money.refuteLe _ _ q251 :)
                                                                             have q255 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                             have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q110 _ q255)
                                                                             have q257 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q216 _ q256)
                                                                             let q258 := q98 + q232
                                                                             let q259 := q238 + q258
                                                                             have q260 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q259 _ q257) (@HeckeWeil.Money.payRight 40960000 _ q218 q259 q79
                                                                               (@HeckeWeil.Money.payRight 40960000 q196 q201 q217 q79 q199))
                                                                             have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                                               (HeckeWeil.Money.payLeaf 40960000 40960000 q109)
                                                                             have q262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q261
                                                                             have q263 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q216 _ q262)
                                                                             have q267 := HeckeWeil.Money.payLeaf 0 283893751483187199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1
                                                                             have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q267
                                                                             have q269 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q268)
                                                                             let q270 := HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q109)
                                                                             let q271 := q216 + q270
                                                                             let q272 := q271 + q196
                                                                             let q273 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q237 + q258 + q272
                                                                             have q274 := HeckeWeil.Money.payScale 40959998771199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876312324 6931 q273
                                                                               (q259 + q272) 1 (HeckeWeil.Money.payLeft _ _ _ q272 _ q269)
                                                                             have q275 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763123240000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q236 _ q275)
                                                                             have q277 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q276)
                                                                             let q278 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199975423999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997526901840000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236) + q258 + q272
                                                                             have q279 := HeckeWeil.Money.payScale 40959998771199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876312324 10000 q273 q278
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q277
                                                                             have q280 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763301670000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q236 _ q280)
                                                                             have q282 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q281)
                                                                             let q283 := HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236
                                                                             let q284 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q283 + q258 + q272
                                                                             have q285 := HeckeWeil.Money.payScale 40959998771199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876330167 10000 q284 q278
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q282
                                                                             have q286 := HeckeWeil.Money.payLeaf 0 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1
                                                                             have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q286
                                                                             have q288 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payLeft _ _ _ q283 _ q287)
                                                                             let q289 := HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q283 + q258 + q272
                                                                             have q290 := HeckeWeil.Money.payScale 40959998771199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876330167 6932 q284 q289 1
                                                                               (HeckeWeil.Money.payLeft _ _ _ q272 _ q288)
                                                                             have q293 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 190210000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q294 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q236 _ q293)
                                                                             have q295 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q294)
                                                                             let q296 := HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236) + q258
                                                                             let q297 := q296 + q272
                                                                             have q298 := HeckeWeil.Money.payScale 10000 19021 q297 q289 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q295
                                                                             have q299 := HeckeWeil.Money.payScale 10000 4096 q297 (q296 + (q271 + (q195 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 40960000 q272 _ q296 _ (@HeckeWeil.Money.payRight 40960000 q196 _ q271 _
                                                                               (@HeckeWeil.Money.payRight 40960000 _ _ q195 _ q177)))
                                                                             have q300 := HeckeWeil.Money.payLeft _ _ _ (q195 + (HeckeWeil.Money.scale 8191999754240000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _
                                                                               (@HeckeWeil.Money.payLeft 122880000 q216 _ q270 q74 (@HeckeWeil.Money.payRight 122880000 q208 q107 _ q74 (HeckeWeil.Money.payLeaf 0 122880000 q74)))
                                                                             let q302 := q195 + (HeckeWeil.Money.scale 4095999877120000 (Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                             have q303 := HeckeWeil.Money.payLeft _ _ _ q302 _ (@HeckeWeil.Money.payLeft 4095999877120000 _ _ q270 q69 (@HeckeWeil.Money.payLeft 4095999877120000 _ _ q107 q69
                                                                               (@HeckeWeil.Money.payLeaf 4096000122880000 4095999877120000 q69)))
                                                                             have q306 := HeckeWeil.Money.payLeft _ _ _ q302 _ (@HeckeWeil.Money.payLeft 4096000000000000 q108 _ q270 q69
                                                                               (@HeckeWeil.Money.payLeft 4096000000000000 _ _ q107 q69 (@HeckeWeil.Money.payLeaf 4096000000000000 4096000000000000 q69)))
                                                                             let q308 := q108 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) + q110)) + q115
                                                                             have q309 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ q240
                                                                             have q310 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q309
                                                                             have q311 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q310)
                                                                             have q313 := HeckeWeil.Money.payLeaf 163840000 40960000 (Real.log 1)
                                                                             have q314 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q313)
                                                                             have q315 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q314
                                                                             have q316 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q315)
                                                                             have q317 := HeckeWeil.Money.payLeaf 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 81920000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             have q318 := HeckeWeil.Money.payRight _ _ _
                                                                               (HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q103 _ q317)
                                                                             have q319 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q318)
                                                                             let q320 := q105 + q258
                                                                             have q321 := HeckeWeil.Money.payScale 40960000 2
                                                                               (HeckeWeil.Money.scale 283934711481958399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 4095999877120000
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599987711999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q103) + q258 + q308) (q320 + q308) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q319
                                                                             have q322 := HeckeWeil.Money.payRight _ _ _ q320 _ (@HeckeWeil.Money.payLeft 40960000 _ q113 q115 _ (@HeckeWeil.Money.payRight 40960000 _ q112 q108 _ q256))
                                                                             have q328 := fun (q58 : q59 = q60 → q30 = q31 → 0 < q53 → q6 ≤ q30 → 0 < q31) (q61 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : q31 ≤ q6) (q63 : 0 < q64) (q65 : q68 = q69 + q70)
                                                                               (q71 : q6 ≤ q30) (q72 : q74 = Real.log (HeckeWeil.Money.NormLemma.qp 3 0) + q68) (q75 : q30 = q31) (q76 : q69 ≤ q77)
                                                                               (q78 : HeckeWeil.Money.scale 100000000 q77 = HeckeWeil.Money.scale 1 q79) (q80 : Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q69) (q81 : Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 0 1) < q74) (q82 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0))) (q83 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q84 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q85 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log
                                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) (q86 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                                               (q87 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q88 : Real.log 1 = 0) (q89 : Real.log (Real.exp
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                               (q90 : HeckeWeil.Money.scale 1
                                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                                               (q91 : q70 = -q92) (q93 : 0 < HeckeWeil.Money.NormLemma.qp 0 2) (q94 : q59 = q60) => have q120 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                               (HeckeWeil.Money.payLeft _ _ _ q116 _ q106) q119 (@HeckeWeil.Money.weakenEq q70 _ q91) :); have q134 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q133
                                                                               (@HeckeWeil.Money.flipEq _ _ q90) :); have q138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q132)
                                                                               (HeckeWeil.Money.payRight _ _ _ q127 _ q137) (@HeckeWeil.Money.flipEq _ _ q89) :); have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                               (@HeckeWeil.Money.payZero 81920000 _) q143 (HeckeWeil.Money.flipEq _ _ q88) :); have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q153
                                                                               (HeckeWeil.Money.payRight _ _ _ q159 _ q157) (@HeckeWeil.Money.flipEq _ _ q85) :); have q161 := (HeckeWeil.Money.stepLL _ _ _ q138
                                                                               (HeckeWeil.Money.stepLL _ _ _ q144 q160) :); have q162 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q120 q134) q161 :);
                                                                               have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q159 _ q164) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q169 q173)
                                                                               (@HeckeWeil.Money.weakenEq _ _ q84) :); have q188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q183 q186)
                                                                               (HeckeWeil.Money.payLeft _ _ _ q182 _ q187) (@HeckeWeil.Money.flipEq _ _ q83) :); have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q202
                                                                               (@HeckeWeil.Money.weakenEq _ _ q78) :); have q214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q206 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q210 q213)
                                                                               (@HeckeWeil.Money.weakenEq q74 _ q72) :); have q221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q220 (@HeckeWeil.Money.weakenEq q68 _ q65) :);
                                                                               have q222 := (HeckeWeil.Money.stepLL _ _ _ q203 (HeckeWeil.Money.stepLL _ _ _ q214 q221) :); have q223 := (HeckeWeil.Money.stepLL _ _ _
                                                                               (HeckeWeil.Money.stepLL _ _ _ q174 q188) q222 :); have q291 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q274 q279 q87)
                                                                               (HeckeWeil.Money.payLt _ _ _ _ _ _ q285 q290 q86) :); have q301 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 122880000 _ _ q296 _
                                                                               (@HeckeWeil.Money.payRight 122880000 _ _ q271 _ (@HeckeWeil.Money.payRight 122880000 _ _ q195 _ q156))) (HeckeWeil.Money.payRight _ _ _ q296 _ q300) q81 :);
                                                                               have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4095999877120000 _ _ q296 _ (@HeckeWeil.Money.payRight 4095999877120000 _ _ _ _
                                                                               (@HeckeWeil.Money.payRight 4095999877120000 _ _ q195 _ q136))) (HeckeWeil.Money.payRight _ _ _ q296 _ q303) q80 :); have q305 := (HeckeWeil.Money.stepLT _ _ _
                                                                               (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q299 q82) (HeckeWeil.Money.stepTL _ _ _ q301 q304) :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                               (HeckeWeil.Money.payRight _ _ _ q296 _ q306) (@HeckeWeil.Money.payRight 4096000000000000 _ _ q296 q77 (@HeckeWeil.Money.payRight 4096000000000000 q302 q115 _ q77
                                                                               (@HeckeWeil.Money.payLeft 4096000000000000 q195 q114 _ q77 q189))) q76 :); have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q316
                                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ q321 q322) q61 :); have q327 := (fun (q95 : 0 ≤ q53) => have q235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q234
                                                                               (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q53 0 2 q95)) :); have q253 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                               (HeckeWeil.Money.protectCut _ q252 q63 q93 q95) :); have q254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q245 (HeckeWeil.Money.flipEq _ _ q253) :);
                                                                               have q264 := (q58 q94 q75 (HeckeWeil.Money.protectCut _ q252 q63 q93 q95) q71 :); have q265 := (HeckeWeil.Money.flipEq _ _
                                                                               (HeckeWeil.Money.DB.mulLogP _ _ q264) :); have q266 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 (HeckeWeil.Money.payRight _ _ _ q259 _ q263) q265 :);
                                                                               have q292 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q235 q254) (HeckeWeil.Money.stepLT _ _ _ q266 q291) :);
                                                                               have q312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q296 q109 (@HeckeWeil.Money.payLeft 40960000 _ _ q115 q109
                                                                               (@HeckeWeil.Money.payRight 40960000 _ q270 q108 q109 q262))) q311 (@HeckeWeil.Money.Bridge.cmpLe _ q31 q109 (@HeckeWeil.Money.Bridge.right q31) _ q6 _
                                                                               (HeckeWeil.Money.Bridge.right q6) q264 q62) :); have q324 := (HeckeWeil.Money.stepLL _ _ _ q307 (HeckeWeil.Money.stepLL _ _ _ q312 q323) :);
                                                                               have q325 := (HeckeWeil.Money.stepTT _ _ _ q292 (HeckeWeil.Money.stepTL _ _ _ q305 q324) :); have q326 := (HeckeWeil.Money.stepLT _ _ _
                                                                               (HeckeWeil.Money.stepLL _ _ _ q162 q223) q325 :); (HeckeWeil.Money.crash _ q326 :) :); (HeckeWeil.Money.refuteLe _ _ q327 :)
                                                                             let q334 := HeckeWeil.Money.scale 0 q53
                                                                             let q335 := HeckeWeil.Money.scale 100 q31 + HeckeWeil.Money.scale 100 q30
                                                                             let q336 := q60 + q334 + q335
                                                                             have q337 := HeckeWeil.Money.payScale 1 1 q336 (q60 + q59 + q335) q53 (@HeckeWeil.Money.payLeft 1 _ _ _ q53 (@HeckeWeil.Money.payRight 1 _ q59 q60 q53
                                                                               (@HeckeWeil.Money.payLeaf 0 1 q53)))
                                                                             have q338 := HeckeWeil.Money.payScale 1 100 q336 (HeckeWeil.Money.scale 200 q6 + q334 + q335) q6 (@HeckeWeil.Money.payLeft 100 _ _ q335 q6
                                                                               (@HeckeWeil.Money.payLeft 100 q60 _ q334 q6 (@HeckeWeil.Money.payLeaf 100 100 q6)))
                                                                             have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q31) _ (HeckeWeil.Money.payLeaf 0 100 q30)
                                                                             have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q334) _ q340
                                                                             have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q30) _ (HeckeWeil.Money.payLeaf 100 100 q31)
                                                                             have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6 + q334) _ q342
                                                                             have q345 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q6 + q334 + (HeckeWeil.Money.scale 200 q31 + HeckeWeil.Money.scale 0 q30))
                                                                             have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q6) _ (HeckeWeil.Money.payLeaf 0 1 q53)
                                                                             have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q31 + HeckeWeil.Money.scale 0 q30) _ q346
                                                                             have q353 := fun (q329 : q59 = q60) (q330 : q30 = q31) (q331 : 0 < q53) (q332 : q6 ≤ q30) => have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q338
                                                                               (HeckeWeil.Money.weakenEq _ _ q329) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q341 q343 (HeckeWeil.Money.weakenEq _ _ q330) :);
                                                                               have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q6 (@HeckeWeil.Money.payLeft 100 q60 _ q59 q6
                                                                               (@HeckeWeil.Money.payLeaf 100 100 q6))) (@HeckeWeil.Money.payRight 100 _ q335 _ q30 q340) q332 :); have q352 := (fun (q333 : q31 ≤ 0) =>
                                                                               have q349 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q31 _ (@HeckeWeil.Money.payRight 100 _ _ _ q31 q342)
                                                                               (@HeckeWeil.Money.payZero 100 _) q333) q348 :); have q350 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q345 q347 q331) q349 :);
                                                                               have q351 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q339 q344) q350 :); (HeckeWeil.Money.crash _ q351 :) :);
                                                                               (HeckeWeil.Money.refuteLe _ _ q352 :)
                                                                             have q358 := fun (q354 : 0 < q66) => have q357 := (fun (q355 : q64 ≤ 0) => have q356 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q64) q355 :);
                                                                               (HeckeWeil.Money.absurdLe _ _ q356 q354 :) :); (HeckeWeil.Money.refuteLe _ _ q357 :)
                                                                             have q364 := fun (q359 : 0 < q67) (q360 : 0 ≤ q3) => have q363 := (fun (q361 : q66 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                               (HeckeWeil.Money.DB.mulNB _ _ q360 q361) q359 :); (HeckeWeil.Money.refuteLe _ _ q363 :)
                                                                             have q369 := fun (q365 : 0 < q73) => have q368 := (fun (q366 : q67 ≤ 0) => have q367 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 3 0 q67) q366 :);
                                                                               (HeckeWeil.Money.absurdLe _ _ q367 q365 :) :); (HeckeWeil.Money.refuteLe _ _ q368 :)
                                                                             have q370 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
                                                                             have q371 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                                             have q372 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                                             have q373 := HeckeWeil.Money.NormLemma.tr _ _ _ q372 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                                             have q374 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q373
                                                                             have q375 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                                             have q376 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q374 q375)
                                                                             have q377 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q53 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _
                                                                               (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q6 _)) q376
                                                                             have q378 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q377)
                                                                             have q379 := HeckeWeil.Money.NormLemma.tr _ _ _ q378 (HeckeWeil.Money.NormLemma.ti1' q66)
                                                                             have q380 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q6 * 100) (1 / 3)))) _ q371 q379
                                                                             have q381 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q380
                                                                             have q382 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q381 (HeckeWeil.Money.NormLemma.rr q3)
                                                                             have q383 := HeckeWeil.Money.NormLemma.tr _ _ _ q382 (@HeckeWeil.Money.NormLemma.tr _ _ q73 (@HeckeWeil.Money.NormLemma.tiass _ q66 q3)
                                                                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q67 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q66 q3)))
                                                                             have q384 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                             have q385 := HeckeWeil.Money.NormLemma.tr _ _ _ q384 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                                             have q386 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q385
                                                                             have q387 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                                             have q388 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q386 q387)
                                                                             have q389 := HeckeWeil.Money.Translate.r_le q4 _ _ _ q383 q388
                                                                             have q392 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                                                             have q394 := HeckeWeil.Money.stepTL _ _ _ q45 (HeckeWeil.Money.flipEq _ _ q48)
                                                                             have q395 := HeckeWeil.Money.DB.logPosLe _ _ q394 (HeckeWeil.Money.weakenEq _ _ q48)
                                                                             have q397 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                                                             have q398 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                                                             have q399 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                                             have q400 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                                             have q401 := HeckeWeil.Money.NormLemma.tr _ _ _ q398 (HeckeWeil.Money.NormLemma.tr _ _ _ q399 q400)
                                                                             have q402 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q401
                                                                             have q403 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q402) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                                                             have q404 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q403
                                                                             have q405 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                                             have q406 := HeckeWeil.Money.NormLemma.tr _ _ _ q397 (HeckeWeil.Money.NormLemma.tr _ _ _ q404 q405)
                                                                             have q407 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q406
                                                                             have q408 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q25) q407
                                                                             have q409 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q408
                                                                             have q410 := HeckeWeil.Money.Translate.yes _ _ q409 (y_small u)
                                                                             have q411 := HeckeWeil.Money.DB.logPosLe _ _ (@HeckeWeil.Money.stepTL _ _ q3 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _
                                                                               (@HeckeWeil.Money.Translate.r_le _ q3 _ q3 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q24) (HeckeWeil.Money.NormLemma.rr q3)) (@y_big u))) q410
                                                                             have q412 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q25)
                                                                             have q414 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                             have q415 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                                             have q418 := fun (q1 : ¬q4 ≤ 1 / 2) => have q390 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q389 q1) :);
                                                                               have q391 := (HeckeWeil.Money.protectCut _ q369 (HeckeWeil.Money.stepLT _ _ _ q370 q390) :); have q393 := (HeckeWeil.Money.protectCut _ q358
                                                                               (HeckeWeil.Money.protectCut _ q364 q391 q392) :); have q396 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q370 q390) :);
                                                                               have q413 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1) q390 :); have q416 := (HeckeWeil.Money.protectCut _ q328
                                                                               (HeckeWeil.Money.protectCut _ q353) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                                                                               (HeckeWeil.Money.Bridge.dyadic _ _ _ q7 2) HeckeWeil.Money.DB.onePos q18) q50 q393 (HeckeWeil.Money.DB.mulLogP _ _ q391) q395 q396
                                                                               (HeckeWeil.Money.DB.rpLog _ _ _ q43 q44) q411 (HeckeWeil.Money.DB.rpQ _ 0 99999999 q412) (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _)
                                                                               (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q3 _ q3 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q24) (HeckeWeil.Money.NormLemma.rr q3))
                                                                               (@y_big u))) q413 q414 (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                                               (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q415 (Real.log_inv q64)
                                                                               (HeckeWeil.Money.NormLemma.qp_pos 0 2) (HeckeWeil.Money.DB.mulScale 99 0 q6) :); have q417 := (HeckeWeil.Money.protectCut _ q57
                                                                               (HeckeWeil.Money.relax _ _ q416) :); (HeckeWeil.Money.badPair _ _ q51 q417 :)
                                                                             exact Classical.byContradiction q418))
  change 1 ≤ pair Yc F
  linarith only [mono, loss, err]

variable {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (ho : hpOrth W.port q) (hs : SourceV m l q Y s)
include ho hs

set_option maxHeartbeats 4000000 in
lemma seedV : SeedV t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photoV m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_imageV hm (orbit_centerV l)).trans_le (by norm_num)) (by positivity)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [show 4 * seedErrV u ≤ 1/2 by (set_option backward.isDefEq.respectTransparency false in
                                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                       have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let qq4 := Real.log (Nat.cast (Param.r u.base))
                                                       have qq5 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                       have qq15 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq7 : HeckeWeil.Money.scale 10000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                         (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq6 :); have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                         (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq7 :); have qq14 := (fun (qq8 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                         have qq12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq11 qq8 :); have qq13 := (HeckeWeil.Money.stepTT _ _ _ qq9 (HeckeWeil.Money.stepTT _ _ _ qq10 qq12) :);
                                                         (HeckeWeil.Money.crash _ qq13 :) :); (HeckeWeil.Money.refuteLt _ _ qq14 :)
                                                       have qq16 := HeckeWeil.Money.protectCut _ qq15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                       have qq17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                         (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16
                                                       have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have qq20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq19
                                                       have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ qq20 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq21
                                                       let qq23 : ℝ := Nat.cast u.base.t
                                                       have qq24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq23)
                                                       have qq25 := HeckeWeil.Money.Translate.yes _ _ qq24 (Param.t_big u.base)
                                                       have qq26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq25
                                                       let qq28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq23)
                                                       let qq29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq23
                                                       have qq32 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq29)
                                                       have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq32
                                                       have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq29) _ (HeckeWeil.Money.payLeaf 1 1 qq28)
                                                       have qq35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq34
                                                       have qq40 := fun (qq27 : qq28 = qq29) (qq30 : qq28 ≤ qq4) => have qq36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq33 qq35 (HeckeWeil.Money.flipEq _ _ qq27) :); have qq39 := (fun
                                                         (qq31 : qq4 < qq29) => have qq37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq28 qq4 qq35 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                         (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq30) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq29 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq33 qq31) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq36 qq37) :) :); (HeckeWeil.Money.refuteLt _ _ qq39 :)
                                                       have qq41 := HeckeWeil.Money.NormLemma.ticomm qq23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have qq43 := HeckeWeil.Money.DB.rpPos _ qq23 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have qq44 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                       have qq45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq23 qq23 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq23)))
                                                       have qq46 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq44 qq45) (Param.r_eq u.base)
                                                       have qq47 := HeckeWeil.Money.DB.logPosLe _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
                                                       have qq48 := HeckeWeil.Money.protectCut _ qq40 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42) qq47
                                                       have qq49 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq4) (HeckeWeil.Money.DB.mulPP _ _ qq17 qq26) qq48
                                                       let qq51 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                       have qq55 := fun (qq50 : qq51 ≤ 0) => have qq54 := (fun (qq52 : 0 < qq4) => have qq53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq52 :);
                                                         (HeckeWeil.Money.absurdLt _ _ qq53 qq50 :) :); (HeckeWeil.Money.refuteLt _ _ qq54 :)
                                                       let qq57 := HeckeWeil.Money.scale 1 qq51
                                                       let qq58 := HeckeWeil.Money.scale 100 qq4
                                                       let qq62 := qq51 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                       let qq65 := qq62⁻¹
                                                       let qq66 := HeckeWeil.Money.NormLemma.qp 3 0 * qq65
                                                       let qq67 := Real.log qq66
                                                       let qq68 := Real.log qq65
                                                       let qq71 := Real.log qq23
                                                       let qq83 := Real.log qq62
                                                       let qq87 := Real.log qq29
                                                       let qq88 := HeckeWeil.Money.scale 40960000 qq87
                                                       let qq89 := qq88 + HeckeWeil.Money.scale 40960000 qq71
                                                       let qq90 := qq89 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                       let qq91 := HeckeWeil.Money.scale 122880000 qq67
                                                       have qq92 := HeckeWeil.Money.payLeft _ _ _ qq91 _ (HeckeWeil.Money.payLeaf 0 122880000 qq68)
                                                       have qq93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq92
                                                       let qq94 := HeckeWeil.Money.scale 40960000 (Real.log qq4)
                                                       let qq95 := Real.log qq51
                                                       let qq96 := HeckeWeil.Money.scale 40960000 qq95
                                                       let qq97 := qq94 + qq96
                                                       let qq98 := HeckeWeil.Money.scale 122880000 qq83
                                                       let qq99 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq98
                                                       let qq100 := qq97 + qq99
                                                       let qq101 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + qq100
                                                       have qq102 := HeckeWeil.Money.payRight _ _ _ qq101 _ (HeckeWeil.Money.payLeft _ _ _ qq90 _ qq93)
                                                       have qq103 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 122880000 _ qq99 qq97 qq83
                                                         (@HeckeWeil.Money.payRight 122880000 _ qq98 _ qq83 (@HeckeWeil.Money.payLeaf 0 122880000 qq83)))
                                                       let qq104 := HeckeWeil.Money.scale 0 qq68 + qq91
                                                       let qq105 := qq104 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                       let qq106 := qq105 + qq90
                                                       have qq107 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq103)
                                                       let qq109 := HeckeWeil.Money.scale 0 qq83
                                                       let qq110 := qq97 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq109)
                                                       have qq111 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                       have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq111
                                                       have qq113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ qq112
                                                       have qq114 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq113)
                                                       let qq115 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + qq110
                                                       let qq116 := qq115 + qq106
                                                       have qq117 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq116
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + qq110 + qq106) 1 qq114
                                                       have qq118 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                       have qq119 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1) _ qq118
                                                       have qq120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ qq119
                                                       have qq121 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq120)
                                                       have qq122 := HeckeWeil.Money.payScale 40960000 1 qq116
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 81920000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + qq110 + qq106)
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq121
                                                       have qq124 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                       have qq125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq124
                                                       have qq126 := HeckeWeil.Money.payRight _ _ _ qq105 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq125)
                                                       have qq128 := HeckeWeil.Money.payLeaf 163840000 81920000 (Real.log 1)
                                                       have qq129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq128
                                                       have qq130 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq129
                                                       let qq131 := qq105 + (qq89 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                       have qq132 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq130)
                                                       have qq135 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log 1)
                                                       have qq136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq135
                                                       have qq137 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq136
                                                       have qq138 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq137)
                                                       have qq139 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763491880000 122880000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log 1)) _ qq139
                                                       have qq141 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq140
                                                       have qq142 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq141)
                                                       have qq143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq138 (HeckeWeil.Money.payNeg _ _ _ _ qq142)
                                                       have qq144 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                       have qq145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq144
                                                       have qq146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq145
                                                       have qq147 := HeckeWeil.Money.payRight _ _ _ qq105 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq146)
                                                       let qq148 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + qq110
                                                       let qq150 := qq89 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                       have qq151 := HeckeWeil.Money.payLeaf 40960000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                       have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq151
                                                       have qq153 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq152)
                                                       have qq154 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763614760000 163840000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq154
                                                       have qq156 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq155
                                                       let qq157 := qq104 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq150
                                                       have qq158 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq156)
                                                       have qq159 := HeckeWeil.Money.payScale 81920000 2 (qq148 + qq157)
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + qq110 + qq157) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq158
                                                       have qq160 := HeckeWeil.Money.payLeaf 122880000 81920000 (Real.log 1)
                                                       have qq161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq160
                                                       have qq162 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq161
                                                       have qq163 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq162)
                                                       have qq165 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                       have qq166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ qq165
                                                       have qq167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq166
                                                       let qq168 := qq104 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                       have qq169 := HeckeWeil.Money.payRight _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq167)
                                                       let qq170 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq110
                                                       let qq171 := qq89 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                       let qq172 := qq168 + qq171
                                                       have qq173 := HeckeWeil.Money.payScale 40960000 1 (qq170 + qq172) (qq170 + (qq168 + qq150)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq170 _ qq169)
                                                       have qq174 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                       have qq175 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq174
                                                       have qq176 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq175)
                                                       have qq177 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq173 (HeckeWeil.Money.payRight _ _ _ qq170 _ qq176)
                                                       have qq178 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                       have qq179 := HeckeWeil.Money.payRight _ _ _ qq97 _ (HeckeWeil.Money.payLeft _ _ _ qq109 _ qq178)
                                                       have qq180 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ qq179
                                                       have qq182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq68) _ (HeckeWeil.Money.payLeaf 0 122880000 qq67)
                                                       have qq183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq182
                                                       let qq184 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq109
                                                       let qq185 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + (qq97 + qq184)
                                                       have qq186 := HeckeWeil.Money.payRight _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq183)
                                                       have qq187 := HeckeWeil.Money.payLeaf 0 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                       have qq188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq187
                                                       have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq68 + HeckeWeil.Money.scale 0 qq67) _ qq188
                                                       have qq190 := HeckeWeil.Money.payRight _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq189)
                                                       have qq191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq67) _ (HeckeWeil.Money.payLeaf 0 122880000 qq68)
                                                       have qq192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq191
                                                       have qq193 := HeckeWeil.Money.payRight _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq192)
                                                       have qq195 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 40960000 _ qq97 qq184 qq95
                                                         (@HeckeWeil.Money.payRight 40960000 _ qq96 qq94 qq95 (@HeckeWeil.Money.payLeaf 0 40960000 qq95)))
                                                       let qq196 := HeckeWeil.Money.scale 122880000 qq68
                                                       let qq197 := qq196 + HeckeWeil.Money.scale 0 qq67
                                                       let qq198 := qq197 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                       let qq199 := qq198 + qq171
                                                       let qq200 := qq94 + HeckeWeil.Money.scale 0 qq95
                                                       let qq201 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + (qq200 + qq184) + qq199
                                                       have qq202 := HeckeWeil.Money.payScale 40960000 1 qq201 (qq185 + qq199) qq95 (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq195)
                                                       have qq203 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 122880000 qq184 _ qq200 qq83
                                                         (@HeckeWeil.Money.payRight 122880000 qq109 qq98 _ qq83 (@HeckeWeil.Money.payLeaf 0 122880000 qq83)))
                                                       have qq204 := HeckeWeil.Money.payScale 40960000 3 qq201
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + (qq200 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99 0)) + qq98)) + qq199) qq83 (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq203)
                                                       have qq208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq4) + HeckeWeil.Money.scale 0 qq95) _ (HeckeWeil.Money.payLeft _ _ _ qq98 _ qq178)
                                                       have qq209 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ qq208
                                                       have qq210 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log qq4)
                                                       have qq211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq95) _ qq210
                                                       have qq212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq98) _ qq211
                                                       have qq213 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ qq212
                                                       have qq214 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq209) (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq213)
                                                       have qq215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq4)) _ (HeckeWeil.Money.payLeaf 0 40960000 qq95)
                                                       have qq216 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq99 _ qq215)
                                                       have qq223 := fun (qq217 : 0 < qq62) (qq218 : 0 < HeckeWeil.Money.NormLemma.qp 0 2) (qq219 : 0 ≤ qq51) => have qq222 := (fun (qq220 : qq51 ≤ 0) =>
                                                         have qq221 := (HeckeWeil.Money.DB.rpZeroPos _ _ qq218 qq219 qq220 :); (HeckeWeil.Money.absurdLe _ _ qq221 qq217 :) :); (HeckeWeil.Money.refuteLe _ _ qq222 :)
                                                       have qq227 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                       have qq228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq227
                                                       have qq229 := HeckeWeil.Money.payLeft _ _ _ (qq88 + HeckeWeil.Money.scale 0 qq71 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq197 _ qq228)
                                                       let qq230 := HeckeWeil.Money.scale 0 (Real.log qq4) + qq96 + qq99
                                                       let qq231 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230
                                                       have qq232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq88 qq71
                                                         (@HeckeWeil.Money.payLeaf 0 40960000 qq71))
                                                       have qq233 := HeckeWeil.Money.payRight _ _ _ qq231 _ (HeckeWeil.Money.payRight _ _ _ qq198 _ qq232)
                                                       have qq234 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq229) qq233
                                                       let qq235 := qq197 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                       have qq236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq71) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq87)
                                                       have qq237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq236
                                                       have qq238 := HeckeWeil.Money.payRight _ _ _ qq231 _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq237)
                                                       have qq241 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1
                                                       have qq242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq241
                                                       have qq243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) _ qq242
                                                       let qq244 := HeckeWeil.Money.scale 81920000 qq87 + HeckeWeil.Money.scale 0 qq71
                                                       let qq245 := qq235 + (qq244 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                       have qq246 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq243)
                                                       let qq247 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230 + qq245
                                                       have qq248 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876312324 6931 qq247 (qq231 + qq245) 1 qq246
                                                       have qq249 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763778600000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763123240000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log 1)) _ qq249
                                                       have qq251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq250
                                                       have qq252 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq251)
                                                       let qq253 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997526901840000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230 + qq245
                                                       have qq254 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876312324 10000 qq247 qq253 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) qq252
                                                       have qq256 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763301670000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log 1)) _ qq256
                                                       have qq258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq257
                                                       have qq259 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq258)
                                                       let qq260 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230 + qq245
                                                       have qq261 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876330167 10000 qq260 qq253 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) qq259
                                                       have qq262 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1
                                                       have qq263 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq262
                                                       have qq264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) _ qq263
                                                       have qq265 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq264)
                                                       let qq266 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763600170000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230 + qq245
                                                       have qq267 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999876330167 6932 qq260 qq266 1 qq265
                                                       have qq270 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 190210000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq271 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log 1)) _ qq270
                                                       have qq272 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq271
                                                       have qq273 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq272)
                                                       let qq274 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + qq230
                                                       let qq275 := qq274 + qq245
                                                       have qq276 := HeckeWeil.Money.payScale 10000 19021 qq275 qq266 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq273
                                                       have qq277 := HeckeWeil.Money.payScale 10000 4096 qq275 (qq274 + (qq235 + (qq244 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 245760000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         (@HeckeWeil.Money.payRight 40960000 qq245 _ qq274 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq235 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq244 _ qq167)))
                                                       have qq279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 122880000 _ qq91 qq196 qq67 (HeckeWeil.Money.payLeaf 0 122880000 qq67))
                                                       have qq280 := HeckeWeil.Money.payLeft _ _ _ (qq244 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ qq279
                                                       let qq282 := qq196 + qq91 + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                       have qq283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 qq87) _ (HeckeWeil.Money.payLeaf 0 40960000 qq71)
                                                       have qq284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 122880000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq283
                                                       have qq285 := HeckeWeil.Money.payRight _ _ _ qq274 _ (HeckeWeil.Money.payRight _ _ _ qq282 _ qq284)
                                                       have qq287 := HeckeWeil.Money.payRight _ _ _ qq274 _ (@HeckeWeil.Money.payRight 40960000 qq90 _ qq282 qq87 (@HeckeWeil.Money.payLeft 40960000 qq89 _ _ qq87
                                                         (@HeckeWeil.Money.payLeft 40960000 qq88 _ _ qq87 (HeckeWeil.Money.payLeaf 40960000 40960000 qq87))))
                                                       let qq288 := qq282 + qq90
                                                       have qq289 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 40960000 _ qq97 qq99 _
                                                         (@HeckeWeil.Money.payLeft 40960000 _ qq94 qq96 _ qq210))
                                                       have qq291 := HeckeWeil.Money.payLeaf 163840000 40960000 (Real.log 1)
                                                       have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq291
                                                       have qq293 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq292
                                                       have qq294 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payLeft _ _ _ qq100 _ qq293)
                                                       have qq295 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000 81920000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ qq295
                                                       have qq297 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq296
                                                       have qq298 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payLeft _ _ _ qq100 _ qq297)
                                                       have qq299 := HeckeWeil.Money.payScale 40960000 2
                                                         (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999142720717644 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998763409960000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + qq100 + qq288) (qq101 + qq288) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq298
                                                       have qq300 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq299 (@HeckeWeil.Money.payRight 40960000 qq288 _ qq101 _ (@HeckeWeil.Money.payLeft 40960000 qq282 _ qq90 _
                                                         (@HeckeWeil.Money.payRight 40960000 _ _ _ _ qq228)))
                                                       have qq306 := fun (qq56 : qq57 = qq58 → qq28 = qq29 → 0 < qq51 → qq4 ≤ qq28 → 0 < qq29) (qq59 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq60 : qq29 ≤ qq4) (qq61 : 0 < qq62) (qq63 : qq4 ≤ qq28) (qq64 : qq67 = Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0) + qq68) (qq69 : qq28 = qq29) (qq70 : Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq71) (qq72 : Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 1) < qq67) (qq73 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 24 0))) (qq74 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0)) (qq75 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                         (qq76 : Real.log (HeckeWeil.Money.NormLemma.qp 0 1) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq77 : HeckeWeil.Money.scale 10000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq78 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         (qq79 : Real.log 1 = 0) (qq80 : Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         (qq81 : HeckeWeil.Money.scale 1
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                         (qq82 : qq68 = -qq83) (qq84 : 0 < HeckeWeil.Money.NormLemma.qp 0 2) (qq85 : qq57 = qq58) => have qq108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq107
                                                         (@HeckeWeil.Money.weakenEq qq68 _ qq82) :); have qq123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq117 qq122 (@HeckeWeil.Money.flipEq _ _ qq81) :);
                                                         have qq127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq121 (HeckeWeil.Money.payRight _ _ _ qq115 _ qq126) (@HeckeWeil.Money.flipEq _ _ qq80) :);
                                                         have qq133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) qq132 (HeckeWeil.Money.flipEq _ _ qq79) :); have qq134 := (HeckeWeil.Money.stepLL _ _ _
                                                         (HeckeWeil.Money.stepLL _ _ _ qq108 qq123) (HeckeWeil.Money.stepLL _ _ _ qq127 qq133) :); have qq149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq143
                                                         (HeckeWeil.Money.payRight _ _ _ qq148 _ qq147) (@HeckeWeil.Money.flipEq _ _ qq76) :); have qq164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq153)
                                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq159 qq163) (@HeckeWeil.Money.weakenEq _ _ qq75) :); have qq181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq177
                                                         (HeckeWeil.Money.payLeft _ _ _ qq172 _ qq180) (@HeckeWeil.Money.flipEq _ _ qq74) :); have qq194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq186
                                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq190 qq193) (@HeckeWeil.Money.weakenEq qq67 _ qq64) :); have qq255 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq248 qq254 qq78 :);
                                                         have qq268 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq261 qq267 qq77 :); have qq278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq276 qq277 qq73 :);
                                                         have qq281 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 122880000 _ _ qq274 _ (@HeckeWeil.Money.payRight 122880000 _ _ qq235 _
                                                         (@HeckeWeil.Money.payRight 122880000 _ _ qq244 _ qq146))) (HeckeWeil.Money.payRight _ _ _ qq274 _ qq280) qq72 :); have qq286 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                         (@HeckeWeil.Money.payRight 40960000 _ _ qq274 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ qq244 _ qq125))) qq285 qq70 :);
                                                         have qq301 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq294 qq300 qq59 :); have qq305 := (fun (qq86 : 0 ≤ qq51) => have qq205 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq202 qq204
                                                         (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ qq51 0 2 qq86)) :); have qq206 := (HeckeWeil.Money.stepLL _ _ _ qq181 (HeckeWeil.Money.stepLL _ _ _ qq194 qq205) :);
                                                         have qq207 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq149 qq164) qq206 :); have qq224 := (HeckeWeil.Money.protectCut _ qq223 qq61 qq84 qq86 :);
                                                         have qq225 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq224) :); have qq226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq214
                                                         (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq216) qq225 :); have qq239 := (HeckeWeil.Money.DB.mulLogP _ _ (qq56 qq85 qq69 qq224 qq63) :);
                                                         have qq240 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq234 qq238 (HeckeWeil.Money.flipEq _ _ qq239) :); have qq269 := (HeckeWeil.Money.stepLT _ _ _
                                                         (HeckeWeil.Money.stepLL _ _ _ qq226 qq240) (HeckeWeil.Money.stepTT _ _ _ qq255 qq268) :); have qq290 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq287
                                                         (HeckeWeil.Money.payLeft _ _ _ qq288 _ qq289) (@HeckeWeil.Money.Bridge.cmpLe _ qq29 qq87 (@HeckeWeil.Money.Bridge.right qq29) _ qq4 _ (HeckeWeil.Money.Bridge.right qq4)
                                                         (qq56 qq85 qq69 qq224 qq63) qq60) :); have qq302 := (HeckeWeil.Money.stepLL _ _ _ qq286 (HeckeWeil.Money.stepLL _ _ _ qq290 qq301) :); have qq303 := (HeckeWeil.Money.stepTL _ _ _
                                                         (HeckeWeil.Money.stepLT _ _ _ qq278 qq281) qq302 :); have qq304 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq134 qq207)
                                                         (HeckeWeil.Money.stepTT _ _ _ qq269 qq303) :); (HeckeWeil.Money.crash _ qq304 :) :); (HeckeWeil.Money.refuteLe _ _ qq305 :)
                                                       let qq312 := HeckeWeil.Money.scale 0 qq51
                                                       let qq313 := HeckeWeil.Money.scale 100 qq29 + HeckeWeil.Money.scale 100 qq28
                                                       let qq314 := qq58 + qq312 + qq313
                                                       have qq315 := HeckeWeil.Money.payScale 1 1 qq314 (qq58 + qq57 + qq313) qq51 (@HeckeWeil.Money.payLeft 1 _ _ _ qq51 (@HeckeWeil.Money.payRight 1 _ qq57 qq58 qq51
                                                         (@HeckeWeil.Money.payLeaf 0 1 qq51)))
                                                       have qq316 := HeckeWeil.Money.payScale 1 100 qq314 (HeckeWeil.Money.scale 200 qq4 + qq312 + qq313) qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq313 qq4
                                                         (@HeckeWeil.Money.payLeft 100 qq58 _ qq312 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                       have qq318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq29) _ (HeckeWeil.Money.payLeaf 0 100 qq28)
                                                       have qq319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq312) _ qq318
                                                       have qq320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq28) _ (HeckeWeil.Money.payLeaf 100 100 qq29)
                                                       have qq321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq312) _ qq320
                                                       have qq323 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq4 + qq312 + (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28))
                                                       have qq324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4) _ (HeckeWeil.Money.payLeaf 0 1 qq51)
                                                       have qq325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq29 + HeckeWeil.Money.scale 0 qq28) _ qq324
                                                       have qq331 := fun (qq307 : qq57 = qq58) (qq308 : qq28 = qq29) (qq309 : 0 < qq51) (qq310 : qq4 ≤ qq28) => have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq315 qq316
                                                         (HeckeWeil.Money.weakenEq _ _ qq307) :); have qq322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq319 qq321 (HeckeWeil.Money.weakenEq _ _ qq308) :);
                                                         have qq326 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq323 qq325 qq309 :); have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq4
                                                         (@HeckeWeil.Money.payLeft 100 qq58 _ qq57 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4))) (@HeckeWeil.Money.payRight 100 _ qq313 _ qq28 qq318) qq310 :); have qq330 := (fun
                                                         (qq311 : qq29 ≤ 0) => have qq328 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq29 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq29 qq320)
                                                         (@HeckeWeil.Money.payZero 100 _) qq311) qq327 :); have qq329 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq317 qq322) (HeckeWeil.Money.stepTL _ _ _ qq326 qq328) :);
                                                         (HeckeWeil.Money.crash _ qq329 :) :); (HeckeWeil.Money.refuteLe _ _ qq330 :)
                                                       have qq336 := fun (qq332 : 0 < qq65) => have qq335 := (fun (qq333 : qq62 ≤ 0) => have qq334 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq62) qq333 :);
                                                         (HeckeWeil.Money.absurdLe _ _ qq334 qq332 :) :); (HeckeWeil.Money.refuteLe _ _ qq335 :)
                                                       have qq341 := fun (qq337 : 0 < qq66) => have qq340 := (fun (qq338 : qq65 ≤ 0) => have qq339 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 3 0 qq65) qq338 :);
                                                         (HeckeWeil.Money.absurdLe _ _ qq339 qq337 :) :); (HeckeWeil.Money.refuteLe _ _ qq340 :)
                                                       have qq342 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
                                                       have qq343 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                       have qq344 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                       have qq345 := HeckeWeil.Money.NormLemma.tr _ _ _ qq344 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                       have qq346 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq345
                                                       have qq347 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                       have qq348 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq346 qq347)
                                                       have qq349 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq51 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq348
                                                       have qq350 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq349)
                                                       have qq351 := HeckeWeil.Money.NormLemma.tr _ _ _ qq350 (HeckeWeil.Money.NormLemma.ti1' qq65)
                                                       have qq352 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq4 * 100) (1 / 3)))) _ qq343 qq351
                                                       have qq353 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq352
                                                       have qq354 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                       have qq355 := HeckeWeil.Money.NormLemma.tr _ _ _ qq354 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                       have qq356 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq355
                                                       have qq357 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                       have qq358 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq356 qq357)
                                                       have qq359 := HeckeWeil.Money.Translate.r_le (4 * seedErrV u) _ _ _ qq353 qq358
                                                       have qq362 := HeckeWeil.Money.stepTL _ _ _ qq43 (HeckeWeil.Money.flipEq _ _ qq46)
                                                       have qq363 := HeckeWeil.Money.DB.logPosLe _ _ qq362 (HeckeWeil.Money.weakenEq _ _ qq46)
                                                       have qq366 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                       have qq367 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                       have qq370 := fun (qq1 : ¬4 * seedErrV u ≤ 1 / 2) => have qq360 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq359 qq1) :);
                                                         have qq361 := (HeckeWeil.Money.protectCut _ qq341 (HeckeWeil.Money.stepLT _ _ _ qq342 qq360) :); have qq364 := (HeckeWeil.Money.DB.mulLogP _ _
                                                         (HeckeWeil.Money.stepLT _ _ _ qq342 qq360) :); have qq365 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1) qq360 :);
                                                         have qq368 := (HeckeWeil.Money.protectCut _ qq306 (HeckeWeil.Money.protectCut _ qq331) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                                                         (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16) qq48 (HeckeWeil.Money.protectCut _ qq336 qq361) qq363 qq364 (HeckeWeil.Money.DB.rpLog _ _ _ qq41 qq42)
                                                         (@HeckeWeil.Money.DB.logPosLe _ qq23 (@Real.exp_pos _) qq25) qq365 qq366 (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                         (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq367 (Real.log_inv qq62)
                                                         (HeckeWeil.Money.NormLemma.qp_pos 0 2) (HeckeWeil.Money.DB.mulScale 99 0 qq4) :); have qq369 := (HeckeWeil.Money.protectCut _ qq55 (HeckeWeil.Money.relax _ _ qq368) :);
                                                         (HeckeWeil.Money.badPair _ _ qq49 qq369 :)
                                                       exact Classical.byContradiction qq370)]))
  correlation := c.correlationV hm l hy
  absorb q hq a := c.absorbV hm l q hq a hy
  testF β hβ x := by
    refine (dist_triangle4 ..).trans ((add_le_add (add_le_add
      ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
      (c.testF_photoV hm J W l β hβ x))
      ((dist_gateAct ..).trans_le hy)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                  let qq3 := 4 * seedErrV u + torStepV u + 4 * seedErrV u
                                                  let qq4 := Real.log (Nat.cast (Param.r u.base))
                                                  let qq5 := HeckeWeil.Money.scale 286720000 (Real.log qq4)
                                                  let qq6 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                  let qq7 := Real.log qq6
                                                  let qq8 := HeckeWeil.Money.scale 409600000 qq7
                                                  let qq9 := qq5 + qq8
                                                  let qq10 := qq6 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                  let qq11 := qq10⁻¹
                                                  let qq12 := Real.log qq11
                                                  let qq13 := Real.log qq10
                                                  have qq14 := HeckeWeil.Money.payLeaf 1228800000 1228800000 qq13
                                                  have qq15 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 qq12) _ qq14
                                                  have qq16 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq15
                                                  have qq17 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq16)
                                                  let qq18 := qq6 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                  let qq19 := Real.log qq18
                                                  let qq20 := HeckeWeil.Money.scale 1228800000 qq19
                                                  let qq21 := qq18⁻¹
                                                  let qq22 := Real.log qq21
                                                  let qq23 := qq20 + HeckeWeil.Money.scale 1228800000 qq22
                                                  let qq24 := HeckeWeil.Money.NormLemma.qp 3 0 * qq21
                                                  let qq25 := Real.log qq24
                                                  let qq26 := HeckeWeil.Money.scale 1228800000 qq25
                                                  let qq27 := qq26 + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                  let qq28 := qq23 + qq27
                                                  let qq29 : ℝ := Nat.cast u.base.t
                                                  let qq30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq29
                                                  let qq31 := Real.log qq30
                                                  let qq32 := HeckeWeil.Money.scale 286720000 qq31
                                                  let qq33 := HeckeWeil.Money.scale 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32
                                                  let qq34 := Real.log qq29
                                                  let qq35 := HeckeWeil.Money.scale 286720000 qq34
                                                  let qq36 := qq35 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                  let qq37 := qq33 + qq36
                                                  let qq38 := qq28 + qq37
                                                  have qq39 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq17)
                                                  have qq40 := HeckeWeil.Money.payLeaf 1228800000 1228800000 qq12
                                                  have qq41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2457600000 qq13) _ qq40
                                                  have qq42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq41
                                                  have qq43 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq42)
                                                  have qq44 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq39 (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq43) (@HeckeWeil.Money.flipEq qq12 _ (@Real.log_inv qq10))
                                                  have qq45 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (@HeckeWeil.Money.payLeft 1228800000 _ qq23 qq27 qq22 (@HeckeWeil.Money.payRight 1228800000 _ _ qq20 qq22
                                                    (@HeckeWeil.Money.payLeaf 0 1228800000 qq22)))
                                                  let qq46 := HeckeWeil.Money.scale 2457600000 qq12
                                                  let qq47 := HeckeWeil.Money.scale 2457600000 qq13 + qq46
                                                  let qq48 := qq9 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq47)
                                                  let qq49 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq48
                                                  let qq50 := HeckeWeil.Money.scale 0 qq22
                                                  have qq51 := HeckeWeil.Money.payLeft _ _ _ qq50 _ (HeckeWeil.Money.payLeaf 0 1228800000 qq19)
                                                  have qq52 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq27 _ qq51)
                                                  have qq53 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq52)
                                                  have qq54 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq45) qq53 (@HeckeWeil.Money.weakenEq qq22 _ (@Real.log_inv qq18))
                                                  have qq55 := HeckeWeil.Money.payLeaf 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                  have qq56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq55
                                                  have qq57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq56
                                                  let qq58 := HeckeWeil.Money.scale 0 qq19 + qq50
                                                  let qq59 := qq58 + qq27
                                                  let qq60 := qq59 + qq37
                                                  have qq61 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq57)
                                                  let qq62 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq48
                                                  let qq63 := qq62 + qq60
                                                  have qq64 := HeckeWeil.Money.payScale 286720000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq63 (qq49 + qq60) 1 qq61
                                                  have qq65 := HeckeWeil.Money.payLeaf 286720000 286720000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                  have qq66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1) _ qq65
                                                  have qq67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq66
                                                  have qq68 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq67)
                                                  have qq69 := HeckeWeil.Money.payScale 286720000 1 qq63
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 573440000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq48 + qq60)
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq68
                                                  have qq70 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq64 qq69 (@HeckeWeil.Money.flipEq _ _
                                                    (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                  have qq71 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                  have qq72 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq71
                                                  have qq73 := HeckeWeil.Money.payRight _ _ _ qq33 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq72)
                                                  have qq74 := HeckeWeil.Money.payRight _ _ _ qq62 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq73)
                                                  have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq68 qq74 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                  have qq76 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq44 qq54) (HeckeWeil.Money.stepLL _ _ _ qq70 qq75)
                                                  have qq77 := HeckeWeil.Money.payLeaf 286720000 655360000 (Real.log 1)
                                                  have qq78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq77
                                                  have qq79 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq78
                                                  let qq80 := qq33 + (qq35 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                  have qq81 := HeckeWeil.Money.payLeft _ _ _ (qq59 + qq80) _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq79)
                                                  have qq82 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq81 (@HeckeWeil.Money.payZero 655360000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                  have qq83 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (@HeckeWeil.Money.payRight 942080000 _ qq27 qq58 _ (@HeckeWeil.Money.payRight 942080000 _ _ qq26 _
                                                    (@HeckeWeil.Money.payLeaf 286720000 942080000 _)))
                                                  let qq84 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 286720000 (Real.log 1)) + qq48
                                                  have qq85 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 1884160000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log 1)) _ qq85
                                                  have qq87 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq86
                                                  let qq88 := qq58 + (qq26 + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) + qq80
                                                  have qq89 := HeckeWeil.Money.payLeft _ _ _ qq88 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq87)
                                                  have qq90 := HeckeWeil.Money.payScale 942080000 2 (qq84 + qq88)
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 286720000 (Real.log 1)) + qq48 + qq88) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq89
                                                  have qq91 := HeckeWeil.Money.payLeaf 286720000 942080000 (Real.log 1)
                                                  have qq92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq91
                                                  have qq93 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq92
                                                  have qq94 := HeckeWeil.Money.payLeft _ _ _ qq88 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq93)
                                                  have qq95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq84 _ qq83) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq90 qq94) (@HeckeWeil.Money.weakenEq _ _
                                                    (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                  have qq96 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                  have qq97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq96
                                                  have qq98 := HeckeWeil.Money.payRight _ _ _ qq33 _ (HeckeWeil.Money.payRight _ _ _ qq35 _ qq97)
                                                  let qq99 := qq26 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                  let qq100 := qq58 + qq99
                                                  let qq101 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq48
                                                  have qq102 := HeckeWeil.Money.payRight _ _ _ qq101 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq98)
                                                  let qq103 := qq100 + (qq33 + (qq35 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                  have qq104 := HeckeWeil.Money.payScale 286720000 1 (qq101 + qq103) (qq101 + (qq100 + qq80)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq102
                                                  have qq105 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (@HeckeWeil.Money.payRight 286720000 qq99 _ qq58 _ (@HeckeWeil.Money.payRight 286720000 _ _ qq26 _
                                                    (@HeckeWeil.Money.payLeaf 0 286720000 _)))
                                                  have qq106 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq104 (HeckeWeil.Money.payRight _ _ _ qq101 _ qq105)
                                                  have qq107 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                  have qq108 := HeckeWeil.Money.payRight _ _ _ qq9 _ (HeckeWeil.Money.payLeft _ _ _ qq47 _ qq107)
                                                  have qq109 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq108
                                                  have qq110 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq106 (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq109) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                  have qq111 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq34 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq111)
                                                  let qq113 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq9 + (HeckeWeil.Money.scale 573440000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 99 0)) + qq47))
                                                  have qq114 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq112)
                                                  have qq115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 286720000 qq34)
                                                  have qq116 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq115)
                                                  have qq117 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq114 (HeckeWeil.Money.payRight _ _ _ qq113 _ qq116)
                                                  have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 286720000 286720000 qq31)
                                                  have qq119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq34 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq118
                                                  have qq120 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq119)
                                                  have qq129 := fun (qq121 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq122 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq124 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                    (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq121 :); have qq125 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                    (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq122 :); have qq128 := (fun (qq123 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq126 := (HeckeWeil.Money.stepTL _ _ _ qq125
                                                    (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq123) :);
                                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq124 qq126) :) :); (HeckeWeil.Money.refuteLe _ _ qq128 :)
                                                  have qq130 := HeckeWeil.Money.protectCut _ qq129 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                  have qq131 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                  have qq132 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                  have qq133 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq132
                                                  have qq134 := HeckeWeil.Money.NormLemma.tr _ _ _ qq133 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                  have qq135 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq134
                                                  have qq136 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq135) (HeckeWeil.Money.NormLemma.rr qq29)
                                                  have qq137 := HeckeWeil.Money.Translate.yes _ _ qq136 (Param.t_big u.base)
                                                  have qq138 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq137
                                                  have qq139 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq130 qq138)
                                                  have qq140 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq117 qq120 (HeckeWeil.Money.flipEq _ _ qq139)
                                                  have qq141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 1228800000 _ _ qq46 qq13 qq14)
                                                  have qq142 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq141)
                                                  let qq143 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 573440000 qq31
                                                  let qq144 := qq143 + (HeckeWeil.Money.scale 0 qq34 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                  let qq145 := qq100 + qq144
                                                  let qq146 := HeckeWeil.Money.scale 1228800000 qq13
                                                  let qq147 := qq146 + qq46
                                                  let qq148 := HeckeWeil.Money.scale 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq147
                                                  let qq149 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq9 + qq148) + qq145
                                                  have qq150 := HeckeWeil.Money.payScale 122880000 10 qq149 (qq113 + qq145) qq13 (HeckeWeil.Money.payLeft _ _ _ qq145 _ qq142)
                                                  have qq151 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 122880000 qq9 _ qq148 qq7
                                                    (@HeckeWeil.Money.payRight 122880000 qq8 _ qq5 qq7 (@HeckeWeil.Money.payLeaf 409600000 122880000 qq7)))
                                                  let qq152 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq5 + HeckeWeil.Money.scale 532480000 qq7 + qq148) + qq145
                                                  have qq153 := HeckeWeil.Money.payScale 122880000 1 qq149 qq152 qq7 (HeckeWeil.Money.payLeft _ _ _ qq145 _ qq151)
                                                  let qq156 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq29)
                                                  let qq159 := HeckeWeil.Money.scale 1 qq6
                                                  let qq160 := HeckeWeil.Money.scale 100 qq4
                                                  let qq162 := HeckeWeil.Money.scale 100 qq30 + HeckeWeil.Money.scale 100 qq156
                                                  let qq163 := HeckeWeil.Money.scale 0 qq4 + qq159 + qq162
                                                  have qq164 := HeckeWeil.Money.payScale 1 100 qq163 (qq160 + qq159 + qq162) qq4 (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ qq160 qq159 qq4
                                                    (@HeckeWeil.Money.payLeaf 0 100 qq4)))
                                                  have qq165 := HeckeWeil.Money.payScale 1 1 qq163 (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq6 + qq162) qq6 (@HeckeWeil.Money.payLeft 1 _ _ qq162 qq6
                                                    (@HeckeWeil.Money.payRight 1 qq159 _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)))
                                                  have qq167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 qq156) _ (HeckeWeil.Money.payLeaf 0 100 qq30)
                                                  have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq6) _ qq167
                                                  have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq30) _ (HeckeWeil.Money.payLeaf 100 100 qq156)
                                                  have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq6) _ qq169
                                                  have qq173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq30 + HeckeWeil.Money.scale 100 qq156) _ (@HeckeWeil.Money.payRight 1 qq159 _ qq160 qq6
                                                    (@HeckeWeil.Money.payLeaf 1 1 qq6))
                                                  have qq174 := HeckeWeil.Money.payZero 1 (qq160 + qq159 + (HeckeWeil.Money.scale 0 qq30 + HeckeWeil.Money.scale 100 qq156))
                                                  have qq179 := fun (qq154 : 0 < qq30) (qq155 : qq156 ≤ qq4) (qq157 : qq156 = qq30) (qq158 : qq159 = qq160) => have qq166 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq164 qq165
                                                    (HeckeWeil.Money.flipEq _ _ qq158) :); have qq171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq168 qq170 (HeckeWeil.Money.flipEq _ _ qq157) :);
                                                    have qq172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170 (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ qq160 _ qq4 (@HeckeWeil.Money.payLeaf 0 100 qq4))) qq155 :);
                                                    have qq178 := (fun (qq161 : qq6 < 0) => have qq175 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq173 qq174 qq161 :); have qq176 := (HeckeWeil.Money.stepTT _ _ _ qq175
                                                    (@HeckeWeil.Money.payLt 99 _ _ _ _ qq30 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ qq162 _ qq30 qq167) qq154) :); have qq177 := (HeckeWeil.Money.stepLT _ _ _
                                                    (HeckeWeil.Money.stepLL _ _ _ qq166 qq171) (HeckeWeil.Money.stepLT _ _ _ qq172 qq176) :); (HeckeWeil.Money.crash _ qq177 :) :); (HeckeWeil.Money.refuteLt _ _ qq178 :)
                                                  have qq180 := HeckeWeil.Money.DB.rpPos _ qq29 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                  have qq181 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                  have qq182 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq29 qq29 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq29)))
                                                  have qq183 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq181 qq182
                                                  have qq184 := HeckeWeil.Money.Translate.yes _ _ qq183 (Param.r_eq u.base)
                                                  have qq185 := HeckeWeil.Money.DB.logPosLe _ _ qq180 (HeckeWeil.Money.flipEq _ _ qq184)
                                                  have qq186 := HeckeWeil.Money.NormLemma.ticomm qq29 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq187 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                  have qq188 := HeckeWeil.Money.protectCut _ qq179 (HeckeWeil.Money.DB.mulPP _ _ qq130 qq138) qq185 (HeckeWeil.Money.DB.rpLog _ _ _ qq186 qq187) (HeckeWeil.Money.DB.mulScale 99 0 qq4)
                                                  have qq189 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 9 qq188)
                                                  have qq190 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq150 qq153 qq189
                                                  have qq191 := HeckeWeil.Money.stepLL _ _ _ qq110 (HeckeWeil.Money.stepLL _ _ _ qq140 qq190)
                                                  have qq192 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq82 qq95) qq191
                                                  have qq193 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 409600000 _ _ qq148 qq7
                                                    (@HeckeWeil.Money.payRight 409600000 _ _ qq5 qq7 (@HeckeWeil.Money.payLeaf 122880000 409600000 qq7)))
                                                  let qq194 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq5 + HeckeWeil.Money.scale 122880000 qq7 + qq148)
                                                  let qq195 := qq194 + qq145
                                                  have qq196 := HeckeWeil.Money.payScale 409600000 1 qq195 qq152 qq7 (HeckeWeil.Money.payLeft _ _ _ qq145 _ qq193)
                                                  let qq197 := qq20 + qq50 + qq99 + qq144
                                                  have qq198 := HeckeWeil.Money.payScale 409600000 3 qq195 (qq194 + qq197) qq19 (@HeckeWeil.Money.payRight 1228800000 qq145 _ qq194 qq19 (@HeckeWeil.Money.payLeft 1228800000 qq100 _ qq144 qq19
                                                    (@HeckeWeil.Money.payLeft 1228800000 qq58 _ qq99 qq19 qq51)))
                                                  have qq199 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq196 qq198 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ qq6 0 2 qq188))
                                                  have qq200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq4) + HeckeWeil.Money.scale 122880000 qq7) _ (HeckeWeil.Money.payLeft _ _ _ qq147 _ qq107)
                                                  have qq201 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq200
                                                  have qq202 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log qq4)
                                                  have qq203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 qq7) _ qq202
                                                  have qq204 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq148 _ qq203)
                                                  have qq205 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq197 _ qq201) (HeckeWeil.Money.payLeft _ _ _ qq197 _ qq204)
                                                  have qq206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq4)) _ (HeckeWeil.Money.payLeaf 122880000 286720000 qq7)
                                                  have qq207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq147) _ qq206
                                                  have qq208 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq207
                                                  have qq219 := fun (qq209 : qq159 = qq160) (qq210 : qq156 = qq30) (qq211 : qq156 ≤ qq4) (qq212 : 0 < qq30) => have qq214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170
                                                    (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ qq160 _ qq4 (@HeckeWeil.Money.payLeaf 0 100 qq4))) qq211 :); have qq218 := (fun (qq213 : qq6 ≤ 0) =>
                                                    have qq215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ qq162 qq6 (@HeckeWeil.Money.payRight 1 qq159 _ qq160 qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)))
                                                    (@HeckeWeil.Money.payZero 1 _) qq213 :); have qq216 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq30 (@HeckeWeil.Money.payZero 100 _)
                                                    (@HeckeWeil.Money.payRight 100 _ qq162 _ qq30 qq167) qq212) qq215 :); have qq217 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                                                    (@HeckeWeil.Money.payLe 1 _ qq163 _ qq160 qq159 qq164 qq165 (@HeckeWeil.Money.flipEq qq159 qq160 qq209)) (@HeckeWeil.Money.payLe 100 _ _ _ qq30 qq156 qq168 qq170
                                                    (@HeckeWeil.Money.flipEq qq156 qq30 qq210))) (HeckeWeil.Money.stepLT _ _ _ qq214 qq216) :); (HeckeWeil.Money.crash _ qq217 :) :); (HeckeWeil.Money.refuteLe _ _ qq218 :)
                                                  have qq220 := HeckeWeil.Money.protectCut _ qq219 (HeckeWeil.Money.DB.mulScale 99 0 qq4) (HeckeWeil.Money.DB.rpLog _ _ _ qq186 qq187) qq185 (HeckeWeil.Money.DB.mulPP _ _ qq130 qq138)
                                                  have qq221 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq220)
                                                  have qq222 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq205 (HeckeWeil.Money.payLeft _ _ _ qq197 _ qq208) qq221
                                                  have qq223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 1228800000 qq25)
                                                  have qq224 := HeckeWeil.Money.payRight _ _ _ (qq20 + qq50) _ qq223
                                                  let qq225 := HeckeWeil.Money.scale 0 (Real.log qq4) + qq8 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq147)
                                                  let qq226 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225
                                                  have qq227 := HeckeWeil.Money.payRight _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq224)
                                                  have qq228 := HeckeWeil.Money.payLeaf 0 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                  have qq229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq25) _ qq228
                                                  have qq230 := HeckeWeil.Money.payRight _ _ _ (qq20 + qq50) _ qq229
                                                  have qq231 := HeckeWeil.Money.payRight _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq230)
                                                  have qq232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq25 + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                    (@HeckeWeil.Money.payRight 1228800000 qq50 _ qq20 qq22 (@HeckeWeil.Money.payLeaf 0 1228800000 qq22))
                                                  have qq233 := HeckeWeil.Money.payRight _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq232)
                                                  have qq234 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) qq220
                                                  have qq235 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq18) qq234
                                                  have qq236 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 qq21) qq235
                                                  have qq237 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq236)
                                                  have qq238 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq227 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq231 qq233) qq237
                                                  have qq239 := HeckeWeil.Money.payLeaf 0 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1
                                                  have qq240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq239
                                                  have qq241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq240
                                                  let qq242 := qq23 + (HeckeWeil.Money.scale 0 qq25 + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                  let qq243 := qq242 + qq144
                                                  have qq244 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq241)
                                                  let qq245 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225 + qq243
                                                  have qq246 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997515758364 6931 qq245 (qq226 + qq243) 1 qq244
                                                  have qq247 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975157583640000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq247
                                                  have qq249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq248
                                                  have qq250 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq249)
                                                  let qq251 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 57343999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950321966640000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225 + qq243
                                                  have qq252 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997515758364 10000 qq245 qq251 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) qq250
                                                  have qq253 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq246 qq252 HeckeWeil.Money.LogConst.lower
                                                  have qq254 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161167370000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq254
                                                  have qq256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq255
                                                  have qq257 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq256)
                                                  let qq258 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225 + qq243
                                                  have qq259 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997516116737 10000 qq258 qq251 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) qq257
                                                  have qq260 := HeckeWeil.Money.payLeaf 0 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1
                                                  have qq261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq260
                                                  have qq262 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq261
                                                  have qq263 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq262)
                                                  let qq264 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225 + qq243
                                                  have qq265 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997516116737 6932 qq258 qq264 1 qq263
                                                  have qq266 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq259 qq265 HeckeWeil.Money.LogConst.upper
                                                  have qq267 := HeckeWeil.Money.stepLT _ _ _ qq238 (HeckeWeil.Money.stepTT _ _ _ qq253 qq266)
                                                  have qq268 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq199 qq222) qq267
                                                  have qq269 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000 1331470000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq269
                                                  have qq271 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq270
                                                  have qq272 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq271)
                                                  let qq273 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq225
                                                  let qq274 := qq273 + qq243
                                                  have qq275 := HeckeWeil.Money.payScale 70000 19021 qq274 qq264 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq272
                                                  have qq276 := HeckeWeil.Money.payRight _ _ _ qq273 _ (@HeckeWeil.Money.payRight 286720000 qq144 _ qq242 _ (@HeckeWeil.Money.payRight 286720000 _ _ qq143 _
                                                    (@HeckeWeil.Money.payRight 286720000 _ _ _ _ qq97)))
                                                  have qq277 := HeckeWeil.Money.payScale 70000 4096 qq274 (qq273 + (qq242 + (qq143 + (HeckeWeil.Money.scale 0 qq34 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq276
                                                  have qq278 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                  have qq279 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq275 qq277 qq278
                                                  have qq280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq34) _ qq72
                                                  have qq281 := HeckeWeil.Money.payRight _ _ _ qq242 _ (HeckeWeil.Money.payRight _ _ _ qq143 _ qq280)
                                                  have qq282 := HeckeWeil.Money.payRight _ _ _ qq273 _ (@HeckeWeil.Money.payRight 286720000 _ _ qq242 qq34 (@HeckeWeil.Money.payRight 286720000 _ qq36 qq143 qq34
                                                    (@HeckeWeil.Money.payLeft 286720000 _ qq35 _ qq34 (HeckeWeil.Money.payLeaf 0 286720000 qq34))))
                                                  have qq283 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq273 _ qq281) qq282 (@HeckeWeil.Money.DB.logPosLe _ qq29 (@Real.exp_pos _) qq137)
                                                  let qq284 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32 + qq36
                                                  let qq285 := qq242 + qq284
                                                  have qq286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq147) _ (@HeckeWeil.Money.payLeft 286720000 _ qq5 qq8 _ qq202)
                                                  have qq287 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq286
                                                  have qq291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq156) _ (HeckeWeil.Money.payLeaf 0 1 qq30)
                                                  have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq291
                                                  have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq30) _ (HeckeWeil.Money.payLeaf 1 1 qq156)
                                                  have qq294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq293
                                                  have qq299 := fun (qq288 : qq156 = qq30) (qq289 : qq156 ≤ qq4) => have qq295 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq292 qq294 (HeckeWeil.Money.flipEq _ _ qq288) :); have qq298 := (fun
                                                    (qq290 : qq4 < qq30) => have qq296 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq156 qq4 qq294 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                    (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq289) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq30 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq292 qq290) :);
                                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq295 qq296) :) :); (HeckeWeil.Money.refuteLt _ _ qq298 :)
                                                  have qq300 := HeckeWeil.Money.protectCut _ qq299 (HeckeWeil.Money.DB.rpLog _ _ _ qq186 qq187) qq185
                                                  have qq301 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq30) _ _ _ (HeckeWeil.Money.Bridge.right qq4) (HeckeWeil.Money.DB.mulPP _ _ qq130 qq138) qq300
                                                  have qq302 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 286720000 _ _ qq273 qq31 (@HeckeWeil.Money.payRight 286720000 _ _ qq242 qq31
                                                    (@HeckeWeil.Money.payLeft 286720000 _ qq143 qq36 qq31 qq118))) (HeckeWeil.Money.payLeft _ _ _ qq285 _ qq287) qq301
                                                  have qq303 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 1228800000 _ qq46 qq146 qq12 qq40)
                                                  have qq304 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq303)
                                                  let qq305 := qq9 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq146 + HeckeWeil.Money.scale 1228800000 qq12))
                                                  have qq306 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000 2457600000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq306
                                                  have qq308 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq307
                                                  have qq309 := HeckeWeil.Money.payLeft _ _ _ qq285 _ (HeckeWeil.Money.payLeft _ _ _ qq305 _ qq308)
                                                  let qq310 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq305
                                                  have qq311 := HeckeWeil.Money.payScale 1228800000 2
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq305 + qq285) (qq310 + qq285) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq309
                                                  have qq312 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (@HeckeWeil.Money.payRight 1228800000 _ qq27 qq23 qq25 (@HeckeWeil.Money.payLeft 1228800000 _ qq26 _ qq25
                                                    (HeckeWeil.Money.payLeaf 0 1228800000 qq25)))
                                                  have qq313 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq311 (HeckeWeil.Money.payRight _ _ _ qq310 _ qq312)
                                                  let qq315 := qq6 ^ 2
                                                  let qq316 := qq315⁻¹
                                                  let qq317 := qq24 + qq316
                                                  let qq318 := qq317 + qq24
                                                  let qq319 := HeckeWeil.Money.scale 4 qq24
                                                  let qq320 := HeckeWeil.Money.scale 2 qq316
                                                  let qq324 := HeckeWeil.Money.scale 1 qq7
                                                  let qq334 := Real.log qq316
                                                  let qq335 := Real.log qq315
                                                  let qq340 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq25
                                                  let qq341 := HeckeWeil.Money.scale 190000 qq7
                                                  let qq342 := HeckeWeil.Money.scale 500000 qq13
                                                  have qq343 := HeckeWeil.Money.payRight _ _ _ qq342 _ (HeckeWeil.Money.payLeaf 70000 500000 qq12)
                                                  have qq344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq341 _ qq343)
                                                  let qq345 := HeckeWeil.Money.scale 570000 qq19
                                                  let qq346 := HeckeWeil.Money.scale 570000 qq22
                                                  let qq347 := HeckeWeil.Money.scale 570000 qq25
                                                  let qq348 := HeckeWeil.Money.scale 70000 qq335
                                                  let qq349 := HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (qq348 + HeckeWeil.Money.scale 70000 qq334)
                                                  let qq350 := qq345 + (qq346 + qq347) + qq349
                                                  let qq351 := HeckeWeil.Money.scale 70000 qq12
                                                  have qq352 := HeckeWeil.Money.payLeft _ _ _ qq351 _ (HeckeWeil.Money.payLeaf 0 500000 qq13)
                                                  have qq353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq341 _ qq352)
                                                  have qq354 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq350 _ qq353)
                                                  let qq356 := HeckeWeil.Money.scale 0 qq13 + qq351
                                                  let qq357 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000
                                                    (Real.log 1)) + (qq341 + qq356)
                                                  have qq358 := HeckeWeil.Money.payLeft _ _ _ (qq346 + qq347) _ (HeckeWeil.Money.payLeaf 570000 570000 qq19)
                                                  have qq359 := HeckeWeil.Money.payRight _ _ _ qq357 _ (HeckeWeil.Money.payLeft _ _ _ qq349 _ qq358)
                                                  have qq360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1140000 qq19) _ (@HeckeWeil.Money.payLeft 570000 qq346 _ qq347 qq22 (@HeckeWeil.Money.payLeaf 570000 570000 qq22))
                                                  have qq361 := HeckeWeil.Money.payRight _ _ _ qq357 _ (HeckeWeil.Money.payLeft _ _ _ qq349 _ qq360)
                                                  let qq363 := HeckeWeil.Money.scale 1140000 qq22 + qq347
                                                  let qq364 := HeckeWeil.Money.scale 1140000 qq19 + qq363
                                                  let qq365 := qq364 + qq349
                                                  have qq366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 140000 _ qq341 qq356 qq7 (@HeckeWeil.Money.payLeaf 50000 140000 qq7))
                                                  let qq367 := HeckeWeil.Money.scale 50000 qq7 + qq356
                                                  let qq368 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq367
                                                  have qq369 := HeckeWeil.Money.payScale 70000 2 (qq368 + qq365) (qq357 + qq365) qq7 (HeckeWeil.Money.payLeft _ _ _ qq365 _ qq366)
                                                  have qq370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70000 qq334) _ (HeckeWeil.Money.payLeaf 70000 70000 qq335)
                                                  have qq371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq370
                                                  have qq372 := HeckeWeil.Money.payRight _ _ _ qq368 _ (HeckeWeil.Money.payRight _ _ _ qq364 _ qq371)
                                                  have qq375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 140000 qq335) _ (HeckeWeil.Money.payLeaf 0 70000 qq334)
                                                  have qq376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq375
                                                  have qq377 := HeckeWeil.Money.payRight _ _ _ qq368 _ (HeckeWeil.Money.payRight _ _ _ qq364 _ qq376)
                                                  have qq378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq334) _ (HeckeWeil.Money.payLeaf 70000 70000 qq335)
                                                  have qq379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq378
                                                  have qq380 := HeckeWeil.Money.payRight _ _ _ qq368 _ (HeckeWeil.Money.payRight _ _ _ qq364 _ qq379)
                                                  have qq382 := HeckeWeil.Money.payLeaf 570000 570000 (Real.log 1)
                                                  have qq383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15319790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq382
                                                  have qq384 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1) _ qq383
                                                  let qq385 := qq348 + HeckeWeil.Money.scale 0 qq334
                                                  let qq386 := HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq385
                                                  let qq387 := qq364 + qq386
                                                  have qq388 := HeckeWeil.Money.payLeft _ _ _ qq387 _ (HeckeWeil.Money.payLeft _ _ _ qq367 _ qq384)
                                                  have qq390 := HeckeWeil.Money.payLeaf 15318650000 1140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq391 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 570000 (Real.log 1)) _ qq390
                                                  have qq392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1) _ qq391
                                                  have qq393 := HeckeWeil.Money.payLeft _ _ _ qq387 _ (HeckeWeil.Money.payLeft _ _ _ qq367 _ qq392)
                                                  let qq394 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq367
                                                  have qq395 := HeckeWeil.Money.payScale 570000 2 (qq394 + qq387) (qq368 + qq387) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq393
                                                  have qq396 := HeckeWeil.Money.payRight _ _ _ qq394 _ (@HeckeWeil.Money.payRight 570000 qq386 _ qq364 _ (@HeckeWeil.Money.payLeft 570000 _ _ qq385 _
                                                    (@HeckeWeil.Money.payLeaf 570000 570000 _)))
                                                  let qq399 := HeckeWeil.Money.scale 1140000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq385
                                                  let qq400 := qq364 + qq399
                                                  have qq401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 50000 _ _ qq356 qq7 (@HeckeWeil.Money.payLeaf 0 50000 qq7))
                                                  let qq402 := HeckeWeil.Money.scale 0 qq7
                                                  let qq403 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000
                                                    (Real.log 1)) + (qq402 + qq356) + qq400
                                                  have qq404 := HeckeWeil.Money.payScale 50000 1 qq403 (qq394 + qq400) qq7 (HeckeWeil.Money.payLeft _ _ _ qq400 _ qq401)
                                                  let qq405 := qq342 + qq351
                                                  let qq406 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000
                                                    (Real.log 1)) + (qq402 + qq405)
                                                  let qq407 := qq406 + qq400
                                                  have qq408 := HeckeWeil.Money.payScale 50000 10 qq403 qq407 qq13 (@HeckeWeil.Money.payLeft 500000 _ _ qq400 qq13 (@HeckeWeil.Money.payRight 500000 _ _ _ qq13
                                                    (@HeckeWeil.Money.payRight 500000 qq356 _ qq402 qq13 qq352)))
                                                  let qq410 := qq345 + qq363 + qq399
                                                  let qq411 := qq406 + qq410
                                                  have qq412 := HeckeWeil.Money.payScale 190000 3 qq411 qq407 qq19 (@HeckeWeil.Money.payRight 570000 _ qq400 qq406 qq19 (@HeckeWeil.Money.payLeft 570000 _ qq364 qq399 qq19
                                                    (@HeckeWeil.Money.payLeft 570000 qq345 _ qq363 qq19 (HeckeWeil.Money.payLeaf 570000 570000 qq19))))
                                                  have qq413 := HeckeWeil.Money.payLeft _ _ _ qq405 _ (HeckeWeil.Money.payLeaf 0 190000 qq7)
                                                  have qq414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ qq413
                                                  let qq415 := qq341 + qq405
                                                  let qq416 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq415
                                                  have qq417 := HeckeWeil.Money.payScale 190000 1 qq411 (qq416 + qq410) qq7 (HeckeWeil.Money.payLeft _ _ _ qq410 _ qq414)
                                                  have qq419 := HeckeWeil.Money.payLeaf 570000 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                  have qq420 := HeckeWeil.Money.payRight _ _ _ (qq345 + (qq346 + qq347)) _ (HeckeWeil.Money.payLeft _ _ _ qq385 _ qq419)
                                                  have qq421 := HeckeWeil.Money.payLeft _ _ _ qq399 _ (@HeckeWeil.Money.payRight 570000 _ qq363 qq345 qq22 (@HeckeWeil.Money.payLeft 570000 qq346 _ qq347 qq22
                                                    (@HeckeWeil.Money.payLeaf 570000 570000 qq22)))
                                                  have qq422 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq416 _ qq420) (HeckeWeil.Money.payRight _ _ _ qq416 _ qq421)
                                                  have qq423 := HeckeWeil.Money.payLeft _ _ _ qq386 _ (@HeckeWeil.Money.payRight 570000 _ _ qq345 qq25 (@HeckeWeil.Money.payRight 570000 qq347 _ qq346 qq25
                                                    (@HeckeWeil.Money.payLeaf 570000 570000 qq25)))
                                                  let qq426 := qq345 + (qq346 + HeckeWeil.Money.scale 1140000 qq25)
                                                  let qq427 := qq426 + qq386
                                                  have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) _
                                                    (HeckeWeil.Money.payLeaf 0 10618097932 1)
                                                  have qq429 := HeckeWeil.Money.payLeft _ _ _ qq427 _ (HeckeWeil.Money.payLeft _ _ _ qq415 _ qq428)
                                                  let qq430 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 15318650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq415 + qq427
                                                  have qq431 := HeckeWeil.Money.payScale 1531972 6931 qq430 (qq416 + qq427) 1 qq429
                                                  have qq432 := HeckeWeil.Money.payLeaf 15318650000 15319720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq433 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 570000 (Real.log 1)) _ qq432
                                                  have qq434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq433
                                                  have qq435 := HeckeWeil.Money.payLeft _ _ _ qq427 _ (HeckeWeil.Money.payLeft _ _ _ qq415 _ qq434)
                                                  let qq436 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 30638370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq415 + qq427
                                                  have qq437 := HeckeWeil.Money.payScale 1531972 10000 qq430 qq436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq435
                                                  have qq439 := HeckeWeil.Money.payLeaf 15320860000 15317510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq440 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 570000 (Real.log 1)) _ qq439
                                                  have qq441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq440
                                                  have qq442 := HeckeWeil.Money.payLeft _ _ _ qq427 _ (HeckeWeil.Money.payLeft _ _ _ qq415 _ qq441)
                                                  let qq443 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 15320860000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq415 + qq427
                                                  have qq444 := HeckeWeil.Money.payScale 1531751 10000 qq443 qq436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq442
                                                  have qq445 := HeckeWeil.Money.payScale 1531751 6932 qq443 (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15320860000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq415 + qq427) 1 (@HeckeWeil.Money.payLeft 10618097932 _ _ qq427 _
                                                    (@HeckeWeil.Money.payLeft 10618097932 _ _ qq415 _ (@HeckeWeil.Money.payLeft 10618097932 _ _ _ _ (HeckeWeil.Money.payLeaf 0 10618097932 1))))
                                                  have qq447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15320860000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 70000 _ qq405 qq341 qq12 (@HeckeWeil.Money.payRight 70000 _ qq351 qq342 qq12
                                                    (@HeckeWeil.Money.payLeaf 0 70000 qq12)))
                                                  let qq448 := qq341 + (qq342 + HeckeWeil.Money.scale 0 qq12)
                                                  have qq449 := HeckeWeil.Money.payLeaf 15320860000 70000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq450 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 570000 (Real.log 1)) _ qq449
                                                  have qq451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1) _ qq450
                                                  have qq452 := HeckeWeil.Money.payLeft _ _ _ qq427 _ (HeckeWeil.Money.payLeft _ _ _ qq448 _ qq451)
                                                  let qq453 := HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15320930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq448
                                                  have qq454 := HeckeWeil.Money.payScale 70000 1 (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15320860000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq448 + qq427) (qq453 + qq427) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq452
                                                  have qq455 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 570000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (@HeckeWeil.Money.payRight 70000 _ _ qq348 qq334
                                                    (HeckeWeil.Money.payLeaf 0 70000 qq334))
                                                  have qq456 := HeckeWeil.Money.payRight _ _ _ qq453 _ (HeckeWeil.Money.payRight _ _ _ qq426 _ qq455)
                                                  have qq462 := fun (qq457 : qq340 < qq12) (qq458 : 0 < qq11) => have qq461 := (fun (qq459 : qq11 ≤ qq319) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq11 qq12
                                                    (HeckeWeil.Money.Bridge.right qq11) _ qq319 qq340 (@HeckeWeil.Money.Bridge.dyadic _ qq24 qq25 (@HeckeWeil.Money.Bridge.right qq24) 2) qq458 qq459) qq457 :);
                                                    (HeckeWeil.Money.refuteLe _ _ qq461 :)
                                                  have qq466 := HeckeWeil.Money.payLeaf 15319790000 1140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 570000 (Real.log 1)) _ qq466
                                                  have qq468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1) _ qq467
                                                  have qq469 := HeckeWeil.Money.payLeft _ _ _ qq350 _ (HeckeWeil.Money.payLeft _ _ _ qq448 _ qq468)
                                                  have qq470 := HeckeWeil.Money.payScale 570000 2 (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1)) + qq448 + qq350) (qq453 + qq350) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq469
                                                  have qq471 := HeckeWeil.Money.payLeft _ _ _ qq349 _ (@HeckeWeil.Money.payRight 570000 _ _ qq345 qq25 (@HeckeWeil.Money.payRight 570000 qq347 _ qq346 qq25
                                                    (@HeckeWeil.Money.payLeaf 570000 570000 qq25)))
                                                  have qq472 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq470 (HeckeWeil.Money.payRight _ _ _ qq453 _ qq471)
                                                  have qq473 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10618097932 1 + (HeckeWeil.Money.scale 15319790000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 570000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 570000 _ _ qq341 qq12 (@HeckeWeil.Money.payRight 570000 _ _ qq342 qq12
                                                    (@HeckeWeil.Money.payLeaf 0 570000 qq12)))
                                                  have qq478 := fun (qq314 : qq317 = qq317 → qq318 = qq318 → qq11 < qq318 → qq319 < qq11 → qq11 ≤ qq320) (qq321 : qq25 = Real.log (HeckeWeil.Money.NormLemma.qp 3 0) + qq22) (qq322 : 0 < qq11)
                                                    (qq323 : HeckeWeil.Money.scale 3 qq19 = qq324) (qq325 : HeckeWeil.Money.scale 10 qq13 = qq324) (qq326 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq327 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                    (qq328 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq329 : Real.log 1 = 0) (qq330 : qq11 < qq318) (qq331 : qq318 = qq318)
                                                    (qq332 : qq317 = qq317) (qq333 : qq334 = -qq335) (qq336 : qq335 = HeckeWeil.Money.scale 2 qq7) (qq337 : qq22 = -qq19) (qq338 : qq12 = -qq13) =>
                                                    have qq355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq350 _ qq344) qq354 (@HeckeWeil.Money.weakenEq qq12 _ qq338) :);
                                                    have qq362 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq359) qq361 (@HeckeWeil.Money.flipEq qq22 _ qq337) :);
                                                    have qq373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq369 qq372 (@HeckeWeil.Money.flipEq qq335 _ qq336) :); have qq374 := (HeckeWeil.Money.stepLL _ _ _ qq355
                                                    (HeckeWeil.Money.stepLL _ _ _ qq362 qq373) :); have qq381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq377 (HeckeWeil.Money.payNeg _ _ _ _ qq380) (@HeckeWeil.Money.weakenEq qq334 _ qq333) :);
                                                    have qq389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 570000 _) qq388 (HeckeWeil.Money.flipEq _ _ qq329) :); have qq397 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq395 qq388) qq396 (@HeckeWeil.Money.flipEq _ _ qq326) :); have qq398 := (HeckeWeil.Money.stepLL _ _ _ qq381
                                                    (HeckeWeil.Money.stepLL _ _ _ qq389 qq397) :); have qq409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq404 qq408 (@HeckeWeil.Money.flipEq _ qq324 qq325) :);
                                                    have qq418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq412 qq417 (@HeckeWeil.Money.weakenEq _ qq324 qq323) :); have qq424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq422
                                                    (HeckeWeil.Money.payRight _ _ _ qq416 _ qq423) (@HeckeWeil.Money.flipEq qq25 _ qq321) :); have qq425 := (HeckeWeil.Money.stepLL _ _ _ qq409 (HeckeWeil.Money.stepLL _ _ _ qq418 qq424) :);
                                                    have qq438 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq431 qq437 qq328 :); have qq446 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq444 qq445 qq327 :); have qq477 := (fun (qq339 : qq340 < qq12) =>
                                                    have qq463 := (qq314 qq332 qq331 qq330 (HeckeWeil.Money.protectCut _ qq462 qq339 qq322) :); have qq464 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq11) _ qq320 _
                                                    (@HeckeWeil.Money.Bridge.dyadic _ qq316 qq334 (@HeckeWeil.Money.Bridge.right qq316) 1) qq322 qq463 :); have qq465 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payLeft _ _ _ qq427 _ qq447) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq454 qq456) qq464 :); have qq474 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq472
                                                    (HeckeWeil.Money.payLeft _ _ _ qq350 _ qq473) qq339 :); have qq475 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq438 qq446)
                                                    (HeckeWeil.Money.stepLT _ _ _ qq465 qq474) :); have qq476 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq374 qq398) (HeckeWeil.Money.stepLT _ _ _ qq425 qq475) :);
                                                    (HeckeWeil.Money.crash _ qq476 :) :); (HeckeWeil.Money.refuteLt _ _ qq477 :)
                                                  let qq484 := HeckeWeil.Money.scale 2 qq318
                                                  have qq485 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq317 + (qq484 + HeckeWeil.Money.scale 2 qq11)) _ (@HeckeWeil.Money.payLeft 2 qq319 _ qq320 qq24
                                                    (@HeckeWeil.Money.payLeaf 4 2 qq24))
                                                  have qq486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq24) _ (HeckeWeil.Money.payLeaf 2 2 qq316)
                                                  have qq487 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq317 + (qq484 + HeckeWeil.Money.scale 2 qq11)) _ qq486
                                                  let qq489 := HeckeWeil.Money.scale 4 qq316
                                                  have qq490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 qq11) _ (HeckeWeil.Money.payLeaf 0 2 qq318)
                                                  have qq491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq317) _ qq490
                                                  have qq492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq24 + qq489) _ qq491
                                                  have qq493 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq318 + HeckeWeil.Money.scale 2 qq11) _ (HeckeWeil.Money.payLeaf 0 2 qq317)
                                                  have qq494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq24 + qq489) _ qq493
                                                  let qq495 := HeckeWeil.Money.scale 2 qq317
                                                  have qq496 := HeckeWeil.Money.payLeft _ _ _ (qq495 + (HeckeWeil.Money.scale 0 qq318 + HeckeWeil.Money.scale 2 qq11)) _ (@HeckeWeil.Money.payLeft 2 _ _ qq489 qq24
                                                    (@HeckeWeil.Money.payLeaf 6 2 qq24))
                                                  let qq498 := HeckeWeil.Money.scale 8 qq24 + qq489
                                                  have qq499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq318) _ (HeckeWeil.Money.payLeaf 0 2 qq11)
                                                  have qq500 := HeckeWeil.Money.payRight _ _ _ qq498 _ (HeckeWeil.Money.payRight _ _ _ qq495 _ qq499)
                                                  let qq502 := qq319 + qq489
                                                  let qq503 := qq495 + (qq484 + HeckeWeil.Money.scale 0 qq11)
                                                  have qq504 := HeckeWeil.Money.payScale 1 4 (qq502 + qq503) (qq498 + qq503) qq24 (@HeckeWeil.Money.payLeft 4 _ qq498 _ qq24 (@HeckeWeil.Money.payLeft 4 qq319 _ qq489 qq24
                                                    (@HeckeWeil.Money.payLeaf 4 4 qq24)))
                                                  have qq505 := HeckeWeil.Money.payRight _ _ _ qq502 _ (@HeckeWeil.Money.payRight 1 _ _ qq495 qq11 (@HeckeWeil.Money.payRight 1 _ _ qq484 qq11 (@HeckeWeil.Money.payLeaf 0 1 qq11)))
                                                  let qq507 := qq319 + qq320
                                                  have qq508 := HeckeWeil.Money.payRight _ _ _ qq507 _ (@HeckeWeil.Money.payRight 1 _ _ qq495 qq11 (@HeckeWeil.Money.payRight 1 _ _ qq484 qq11 (@HeckeWeil.Money.payLeaf 1 1 qq11)))
                                                  have qq513 := fun (qq479 : qq317 = qq317) (qq480 : qq318 = qq318) (qq481 : qq11 < qq318) (qq482 : qq319 < qq11) => have qq488 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (@HeckeWeil.Money.payRight 2 _ _ _ qq317 (@HeckeWeil.Money.payLeft 2 _ _ _ qq317 (@HeckeWeil.Money.payLeaf 0 2 qq317))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq485 qq487)
                                                    (HeckeWeil.Money.weakenEq _ _ qq479) :); have qq497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq492 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq494 qq496) (HeckeWeil.Money.weakenEq _ _ qq480) :);
                                                    have qq501 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq500 (@HeckeWeil.Money.payRight 2 _ _ qq498 qq318 (@HeckeWeil.Money.payRight 2 _ _ qq495 qq318 (@HeckeWeil.Money.payLeft 2 _ qq484 _ qq318
                                                    (HeckeWeil.Money.payLeaf 0 2 qq318)))) qq481 :); have qq506 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq504 qq505 qq482 :); have qq512 := (fun (qq483 : qq320 < qq11) =>
                                                    have qq509 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq316 (@HeckeWeil.Money.payLeft 2 _ qq502 _ qq316 (@HeckeWeil.Money.payRight 2 qq320 qq489 qq319 qq316
                                                    (HeckeWeil.Money.payLeaf 2 2 qq316)))) qq508 qq483 :); have qq510 := (HeckeWeil.Money.stepTT _ _ _ qq501 (HeckeWeil.Money.stepTT _ _ _ qq506 qq509) :);
                                                    have qq511 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq488 qq497) qq510 :); (HeckeWeil.Money.crash _ qq511 :) :); (HeckeWeil.Money.refuteLt _ _ qq512 :)
                                                  have qq514 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) qq220
                                                  have qq515 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq10) qq514
                                                  have qq516 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                  have qq517 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                  have qq518 := HeckeWeil.Money.NormLemma.tr _ _ _ qq517 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                  have qq519 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq518
                                                  have qq520 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                  have qq521 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq519 qq520)
                                                  have qq522 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq521
                                                  have qq523 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq522)
                                                  have qq524 := HeckeWeil.Money.NormLemma.tr _ _ _ qq523 (HeckeWeil.Money.NormLemma.ti1' qq21)
                                                  let qq525 := qq4 * 100
                                                  have qq526 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ qq525 (1 / 3)))) _ qq516 qq524
                                                  have qq527 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq526
                                                  have qq528 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq525 _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                  have qq529 := HeckeWeil.Money.NormLemma.tr _ _ _ qq528 (HeckeWeil.Money.NormLemma.rpnat qq6 1)
                                                  have qq530 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq525 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) qq529
                                                  have qq531 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq530)
                                                  have qq532 := HeckeWeil.Money.NormLemma.tr _ _ _ qq531 (HeckeWeil.Money.NormLemma.ti1' qq316)
                                                  have qq533 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (L u ^ 2 :)) qq532
                                                  have qq534 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq527 qq533
                                                  have qq535 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq534 qq527
                                                  have qq536 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                                  have qq537 := HeckeWeil.Money.NormLemma.tr _ _ _ qq536 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                  have qq538 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq537
                                                  have qq539 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                  have qq540 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ qq538 qq539)
                                                  have qq541 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq525 _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq540
                                                  have qq542 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq541)
                                                  have qq543 := HeckeWeil.Money.NormLemma.tr _ _ _ qq542 (HeckeWeil.Money.NormLemma.ti1' qq11)
                                                  have qq544 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
                                                  have qq545 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ qq525 (1 / 10)))) _ qq544 qq543
                                                  have qq546 := HeckeWeil.Money.Translate.r_le qq3 (fogV u) _ _ qq535 qq545
                                                  have qq550 := HeckeWeil.Money.payLeaf 942080000 286720000 (Real.log 1)
                                                  have qq551 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq550
                                                  have qq552 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq551
                                                  let qq553 := qq28 + qq284
                                                  have qq554 := HeckeWeil.Money.payLeft _ _ _ qq553 _ (HeckeWeil.Money.payLeft _ _ _ qq305 _ qq552)
                                                  have qq555 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000 573440000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq556 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq555
                                                  have qq557 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq556
                                                  have qq558 := HeckeWeil.Money.payLeft _ _ _ qq553 _ (HeckeWeil.Money.payLeft _ _ _ qq305 _ qq557)
                                                  let qq559 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq305
                                                  have qq560 := HeckeWeil.Money.payScale 286720000 2
                                                    (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq305 + qq553) (qq559 + qq553) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq558
                                                  have qq561 := HeckeWeil.Money.payRight _ _ _ qq28 _ (@HeckeWeil.Money.payLeft 286720000 _ qq33 qq36 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq111))
                                                  have qq562 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq560 (HeckeWeil.Money.payRight _ _ _ qq559 _ qq561)
                                                  have qq563 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have qq569 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                  have qq573 := fun (qq564 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq565 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq567 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                    (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq564 :); have qq568 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                    (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq565 :); have qq572 := (fun (qq566 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                    have qq570 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq569 qq566 :); have qq571 := (HeckeWeil.Money.stepTT _ _ _ qq567 (HeckeWeil.Money.stepTT _ _ _ qq568 qq570) :);
                                                    (HeckeWeil.Money.crash _ qq571 :) :); (HeckeWeil.Money.refuteLt _ _ qq572 :)
                                                  have qq574 := HeckeWeil.Money.protectCut _ qq573 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                  have qq575 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                    (HeckeWeil.Money.Bridge.dyadic _ _ _ qq563 2) HeckeWeil.Money.DB.onePos qq574
                                                  have qq576 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq554 qq562 qq575
                                                  have qq580 := fun (qq1 : ¬qq3 ≤ fogV u) => have qq547 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq546 qq1) :); have qq548 := (HeckeWeil.Money.protectCut _ qq478
                                                    (HeckeWeil.Money.protectCut _ qq513) (HeckeWeil.Money.DB.mulLogP _ _ qq236) qq515 (HeckeWeil.Money.DB.rpQ _ 0 2 qq188) (HeckeWeil.Money.DB.rpQ _ 0 9 qq188)
                                                    (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq547 (HeckeWeil.Money.NormLemma.rr qq318)
                                                    (HeckeWeil.Money.NormLemma.rr qq317) (Real.log_inv qq315) (HeckeWeil.Money.DB.powLog qq6 2) (Real.log_inv qq18) (Real.log_inv qq10) :); have qq549 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (HeckeWeil.Money.payLeft _ _ _ qq285 _ qq304) qq313 qq548 :); have qq577 := (HeckeWeil.Money.stepLL _ _ _ qq302 (HeckeWeil.Money.stepLL _ _ _ qq549 qq576) :);
                                                    have qq578 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq279 qq283) qq577 :); have qq579 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq76 qq192)
                                                    (HeckeWeil.Money.stepTL _ _ _ qq268 qq578) :); (HeckeWeil.Money.crash _ qq579 :)
                                                  exact Classical.byContradiction qq580)))

omit hy

set_option maxHeartbeats 4000000 in
lemma start_roundV (hB : SmallPort B D.n) : StartV t m W Y ((ribbonV u).round Y) := by
  have h := (ribbonV u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_loV,ribbon_hiV] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,
      ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small).prod hB,
      fun p hp => ⟨?_, h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa using hp.sub_right hpFst
    · rw [Levels.cut_round]
      exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
  · have d := (ribbonV u).dist_round_clip Y
    rw [t.rate_cut,Real.sqrt_one,one_mul,ribbon_loV,ribbon_hiV] at d
    exact d.trans ((ribbon_meshV u).trans (by (set_option backward.isDefEq.respectTransparency false in
                                               let qq3 : ℝ := Nat.cast (Param.r u.base)
                                               let qq4 := Real.log qq3
                                               let qq5 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                               let qq6 := HeckeWeil.Money.scale 1 qq5
                                               let qq7 := HeckeWeil.Money.scale 100 qq4
                                               let qq8 : ℝ := Nat.cast u.base.t
                                               let qq9 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq8)
                                               let qq10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq8
                                               let qq14 := qq5 ^ HeckeWeil.Money.NormLemma.qp 0 3
                                               let qq15 := Real.log qq14⁻¹
                                               let qq16 : ℝ := Nat.cast (rowsV u)
                                               let qq17 := qq16⁻¹
                                               let qq18 := Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * qq17)
                                               let qq21 := Real.log qq17
                                               let qq23 := Real.log (P u ^ 90000)
                                               let qq24 := Real.log qq16
                                               let qq26 := Real.log (qq3 ^ 100)
                                               let qq27 := Real.log (P u)
                                               let qq31 := Real.log qq8
                                               let qq46 := Real.log qq14
                                               let qq50 := HeckeWeil.Money.scale 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq27
                                               let qq51 := qq50 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                               have qq52 := HeckeWeil.Money.payLeaf 0 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 qq5
                                               let qq53 := HeckeWeil.Money.scale 62720845870867377585569207641823516735569919999999999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807782400000000 qq4
                                               have qq54 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1) _
                                                 (HeckeWeil.Money.payRight _ _ _ qq53 _ qq52)
                                               let qq55 := Real.log qq4
                                               let qq56 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 qq55
                                               let qq57 := Real.log qq5
                                               let qq58 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq57
                                               let qq59 := qq56 + qq58
                                               let qq60 := HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999861351179743236701130668276663214188609851201945600
                                                 (Real.log 1) + qq59
                                               let qq61 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq46
                                               let qq62 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 99 0)) + qq61
                                               let qq63 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq21
                                               let qq64 := qq62 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq15 + qq63)
                                               let qq65 := qq60 + qq64
                                               have qq66 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq54)
                                               let qq67 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq24
                                               let qq68 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq18
                                               let qq69 := qq68 + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                               let qq70 := qq67 + qq69
                                               let qq71 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq23
                                               let qq72 := Real.log qq10
                                               let qq73 := HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 qq72
                                               let qq74 := HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq73
                                               let qq75 := qq71 + qq74
                                               let qq76 := HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 qq31
                                               let qq77 := qq76 + (HeckeWeil.Money.scale 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq26 + HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                               let qq78 := qq70 + qq75 + qq77
                                               let qq79 := HeckeWeil.Money.scale 0 qq5
                                               let qq80 := HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + (qq53 + qq79) + qq51 + qq65 + qq78
                                               let qq81 := HeckeWeil.Money.scale 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 qq5
                                               let qq82 := HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + (qq53 + qq81)
                                               let qq83 := qq82 + qq51 + qq65
                                               have qq84 := HeckeWeil.Money.payScale 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 1 qq80
                                                 (qq83 + qq78) qq5 (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq66)
                                               have qq85 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1) _
                                                 (@HeckeWeil.Money.payLeft 62720845870867377585569207641823516735569919994879999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807684653427700 qq53 _ qq79 qq4
                                                 (@HeckeWeil.Money.payLeaf 62720845870867377585569207641823516735569919999999999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807782400000000 62720845870867377585569207641823516735569919994879999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807684653427700 qq4))
                                               have qq86 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq85)
                                               let qq87 := HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + (HeckeWeil.Money.scale 125441691741734755171138415283647033471139839994879999999999999999999999999999999999999999999999998890809437945893609045346213305713508878809615467053427700 qq4 + qq79)
                                               let qq88 := qq87 + qq51
                                               have qq89 := HeckeWeil.Money.payScale 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 100 qq80
                                                 (qq88 + qq65 + qq78) qq4 (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq86)
                                               have qq91 := HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq46
                                               have qq92 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq91
                                               have qq93 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq15 + qq63) _ qq92
                                               have qq94 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq93)
                                               have qq95 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq94)
                                               let qq96 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999876756604216210401005038468145079278764312179507200 qq46
                                               have qq97 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96) _
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ _ qq63 qq15
                                                 (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq15))
                                               have qq98 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq97)
                                               have qq100 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq21
                                               let qq101 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999876756604216210401005038468145079278764312179507200 qq15
                                               have qq102 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96) _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq100)
                                               have qq103 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq102)
                                               have qq104 := HeckeWeil.Money.payLeft _ _ _ qq77 _
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq70 qq75 qq24
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq67 qq69 qq24
                                                 (@HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq24)))
                                               let qq105 := qq101 + HeckeWeil.Money.scale 0 qq21
                                               let qq106 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96 + qq105
                                               let qq107 := qq60 + qq106
                                               let qq108 := qq88 + qq107
                                               have qq109 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq104)
                                               have qq112 := HeckeWeil.Money.payLeft _ _ _ qq107 _
                                                 (@HeckeWeil.Money.payRight 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 _ qq51 qq87 qq27
                                                 (@HeckeWeil.Money.payLeft 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 _ qq50 _ qq27
                                                 (@HeckeWeil.Money.payLeaf 0 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq27)))
                                               let qq113 := HeckeWeil.Money.scale 0 qq24
                                               let qq114 := qq113 + qq69
                                               let qq115 := qq114 + qq75 + qq77
                                               let qq116 := HeckeWeil.Money.scale 0 qq27
                                               let qq117 := qq116 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                               let qq118 := qq87 + qq117 + qq107
                                               have qq119 := HeckeWeil.Money.payScale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 90000
                                                 (qq118 + qq115) (qq108 + qq115) qq27 (HeckeWeil.Money.payLeft _ _ _ qq115 _ qq112)
                                               have qq120 := HeckeWeil.Money.payLeft _ _ _ qq77 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq75 _ qq114 qq23
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq71 _ qq74 qq23
                                                 (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq23)))
                                               have qq122 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1) _
                                                 (@HeckeWeil.Money.payLeft 62720845870867377585569207641823516735569919999999999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807782400000000 _ _ qq79 qq4
                                                 (@HeckeWeil.Money.payLeaf 62720845870867377585569207641823516735569919994879999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807684653427700 62720845870867377585569207641823516735569919999999999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807782400000000 qq4))
                                               have qq123 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq122)
                                               let qq124 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999876756604216210401005038468145079278764312179507200 qq23
                                               let qq125 := qq124 + qq74
                                               let qq126 := qq114 + qq125
                                               let qq127 := qq126 + qq77
                                               let qq128 := HeckeWeil.Money.scale 62720845870867377585569207641823516735569919994879999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807684653427700 qq4
                                               let qq129 := qq128 + qq79
                                               let qq130 := HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + qq129 + qq117 + qq107
                                               have qq131 := HeckeWeil.Money.payScale 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 100
                                                 (qq130 + qq127) (qq118 + qq127) qq4 (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq123)
                                               have qq132 := HeckeWeil.Money.payLeaf 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq26
                                               have qq133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 (Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq132
                                               have qq134 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq76 _ qq133)
                                               have qq135 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payRight _ _ _ qq126 _ qq134)
                                               have qq137 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 486668594536263397771438459491785389523865698304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                               have qq138 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq137)
                                               let qq139 := HeckeWeil.Money.scale 1254416917417347551711384152836470334711398399999999999999999999999999999999999999999999999999999988908094379458936090453462133057135088788096155648000000 qq26
                                               let qq140 := qq126 + (qq76 + (qq139 + HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 (Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                               have qq141 := HeckeWeil.Money.payLeft _ _ _ qq140 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq138)
                                               let qq142 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + qq129
                                               let qq143 := qq142 + qq117
                                               let qq144 := qq143 + qq107
                                               let qq145 := qq144 + qq140
                                               have qq146 := HeckeWeil.Money.payScale 48666859453626339777143845949178538952386569830400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq145
                                                 (qq130 + qq140) 1 qq141
                                               have qq147 := HeckeWeil.Money.payLeaf 48666859453626339777143845949178538952386569830400 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                               have qq148 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq147
                                               have qq149 := HeckeWeil.Money.payRight _ _ _ qq142 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq148)
                                               have qq150 := HeckeWeil.Money.payLeft _ _ _ qq140 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq149)
                                               have qq151 := HeckeWeil.Money.payScale 48666859453626339777143845949178538952386569830400 1 qq145 (qq142 + (qq116 + (HeckeWeil.Money.scale 97333718907252679554287691898357077904773139660800
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq107 + qq140)
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq150
                                               have qq154 := HeckeWeil.Money.payLeaf 48666859453626339777143845949178538952386569830400 48666859453626339777143845949178538952386569830400 (Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                               have qq155 := HeckeWeil.Money.payRight _ _ _ qq76 _ (HeckeWeil.Money.payRight _ _ _ qq139 _ qq154)
                                               have qq156 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq155
                                               have qq157 := HeckeWeil.Money.payRight _ _ _ qq144 _ (HeckeWeil.Money.payRight _ _ _ qq126 _ qq156)
                                               have qq159 := HeckeWeil.Money.payRight _ _ _ qq143 _
                                                 (@HeckeWeil.Money.payLeft 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999812684320289610361353524430714035649657464632115200 _ qq60 qq106 _
                                                 (@HeckeWeil.Money.payLeft 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999812684320289610361353524430714035649657464632115200 _ _ qq59 _
                                                 (@HeckeWeil.Money.payLeaf 48666859453626339777143845949178538952386569830400 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999812684320289610361353524430714035649657464632115200 _)))
                                               let qq160 := qq139 + HeckeWeil.Money.scale 97333718907252679554287691898357077904773139660800 (Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                               let qq161 := qq76 + qq160
                                               let qq162 := qq161 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                               have qq163 := HeckeWeil.Money.payLeft _ _ _ (qq126 + qq162) _ qq159
                                               have qq165 := HeckeWeil.Money.payLeft _ _ _ qq125 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq69 qq113 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ _ qq68 _
                                                 (@HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _)))
                                               let qq166 := HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 (Real.log 1) + qq59 + qq106
                                               let qq167 := qq143 + qq166
                                               have qq168 := HeckeWeil.Money.payRight _ _ _ qq167 _ (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq165)
                                               have qq169 := HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                               have qq170 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq169
                                               have qq171 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq170
                                               let qq172 := qq113 + (qq68 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) + qq125
                                               have qq173 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq171)
                                               let qq174 := qq172 + qq162
                                               let qq175 := qq172 + (qq161 + (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999876756604216210401005038468145079278764312179507200
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                               let qq176 := qq167 + qq175
                                               have qq177 := HeckeWeil.Money.payScale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 1
                                                 (qq167 + qq174) qq176 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ qq167 _ qq173)
                                               have qq178 := HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
                                               have qq179 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999876756604216210401005038468145079278764312179507200 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ qq178
                                               have qq180 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq179
                                               have qq181 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq180)
                                               have qq182 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq177 (HeckeWeil.Money.payRight _ _ _ qq167 _ qq181)
                                               have qq185 := HeckeWeil.Money.payLeaf 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000 146348640365357214366328151164254872382996479999999999999999999999999999999999999999999999999999998705944344270209210552903915523332427025277884825600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq185
                                               have qq187 := HeckeWeil.Money.payRight _ _ _ qq142 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq186)
                                               have qq188 := HeckeWeil.Money.payLeft _ _ _ qq175 _ (HeckeWeil.Money.payLeft _ _ _ qq166 _ qq187)
                                               let qq189 := qq142 + (qq116 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850922847311258256928894419891658280874803199999999999999999999999999999999999999999999999999999998753926795194405171174331576324419341044212668825600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                               have qq190 := HeckeWeil.Money.payScale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 21 qq176
                                                 (qq189 + qq166 + qq175) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq188
                                               have qq191 := HeckeWeil.Money.payLeaf 48666859453626339777143845949178538952386569830400 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log 1)
                                               have qq192 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq59 _ qq191)
                                               have qq193 := HeckeWeil.Money.payLeft _ _ _ qq175 _ (HeckeWeil.Money.payRight _ _ _ qq189 _ qq192)
                                               have qq195 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999383783021081052005025192340725396393821560897536000
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                               have qq196 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq195
                                               have qq197 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq196
                                               have qq198 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq197)
                                               let qq199 := qq189 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999987045161561731540279663080021718178334542659584000
                                                 (Real.log 1) + qq59 + qq106)
                                               let qq200 := qq172 + (qq161 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 141121903209451599567530717194102912655032319999999999999999999999999999999999999999999999999999998752160617689130310176014489968927697488660817510400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                               have qq201 := HeckeWeil.Money.payScale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 10
                                                 (qq199 + qq174) (qq199 + qq200) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq199 _ qq198)
                                               have qq202 := HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999987045161561731540279663080021718178334542659584000 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log 1)
                                               have qq203 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq59 _ qq202)
                                               have qq204 := HeckeWeil.Money.payLeft _ _ _ qq200 _ (HeckeWeil.Money.payRight _ _ _ qq189 _ qq203)
                                               let qq206 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999925423463669836740782182314094257817716698749337600
                                                 (Real.log 1) + qq59
                                               have qq207 := HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                               have qq208 := HeckeWeil.Money.payLeft _ _ _ qq105 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq207)
                                               have qq209 := HeckeWeil.Money.payRight _ _ _ qq189 _ (HeckeWeil.Money.payRight _ _ _ qq206 _ qq208)
                                               have qq210 := HeckeWeil.Money.payLeaf 141121903209451599567530717194102912655032319999999999999999999999999999999999999999999999999999998752160617689130310176014489968927697488660817510400 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                               have qq211 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq210
                                               have qq212 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq211
                                               have qq213 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq212)
                                               let qq214 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96
                                               let qq215 := qq214 + qq105
                                               let qq216 := qq206 + qq215
                                               let qq217 := qq189 + qq216
                                               let qq218 := qq161 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 142864148928086804500463195184153565897687039999999999999999999999999999999999999999999999999999998736755193216156610301644298487062607334199839948800
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                               let qq219 := qq172 + qq218
                                               let qq220 := qq217 + qq219
                                               have qq221 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 1
                                                 (qq217 + qq200) qq220 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq217 _ qq213)
                                               have qq222 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                               have qq223 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 142864148928086804500463195184153565897687039999999999999999999999999999999999999999999999999999998736755193216156610301644298487062607334199839948800 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq222
                                               have qq224 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq223
                                               have qq225 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq224)
                                               have qq226 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq221 (HeckeWeil.Money.payRight _ _ _ qq217 _ qq225)
                                               have qq228 := HeckeWeil.Money.payLeaf 850922847311258256928894419891658280874803199999999999999999999999999999999999999999999999999999998753926795194405171174331576324419341044212668825600 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078044876800
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq228
                                               have qq230 := HeckeWeil.Money.payRight _ _ _ qq142 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq229)
                                               have qq231 := HeckeWeil.Money.payLeft _ _ _ qq219 _ (HeckeWeil.Money.payLeft _ _ _ qq216 _ qq230)
                                               let qq232 := qq142 + (qq116 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 854407338748528666794759375871759587360112639999999999999999999999999999999999999999999999999999998723115946248457771425591193360689160735290713702400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                               have qq233 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 2 qq220
                                                 (qq232 + qq216 + qq219) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq231
                                               have qq234 := HeckeWeil.Money.payRight _ _ _ qq232 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq206 _ qq215 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 _ _ qq59 _
                                                 (@HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999925423463669836740782182314094257817716698749337600 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 _)))
                                               have qq235 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq233 (HeckeWeil.Money.payLeft _ _ _ qq219 _ qq234)
                                               have qq239 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq18
                                               have qq240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ qq239
                                               have qq241 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq240)
                                               let qq242 := HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000
                                                 (Real.log 1) + qq59
                                               let qq243 := qq232 + (qq242 + qq215)
                                               have qq244 := HeckeWeil.Money.payRight _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq218 _ qq241)
                                               have qq245 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                               have qq246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq18) _ qq245
                                               have qq247 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq246)
                                               have qq248 := HeckeWeil.Money.payRight _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq218 _ qq247)
                                               let qq249 := HeckeWeil.Money.scale 0 qq18 + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                               let qq250 := qq113 + qq249
                                               let qq251 := qq250 + qq125
                                               let qq252 := qq251 + qq218
                                               have qq253 := HeckeWeil.Money.payLeft _ _ _ qq252 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ _ qq232 qq21
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq215 _ qq242 qq21
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq105 _ qq214 qq21
                                                 (HeckeWeil.Money.payRight _ _ _ qq101 _ qq100))))
                                               have qq255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq91
                                               let qq256 := qq101 + qq63
                                               have qq257 := HeckeWeil.Money.payRight _ _ _ qq242 _ (HeckeWeil.Money.payLeft _ _ _ qq256 _ qq255)
                                               have qq258 := HeckeWeil.Money.payLeft _ _ _ qq252 _ (HeckeWeil.Money.payRight _ _ _ qq232 _ qq257)
                                               let qq259 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq61 + qq256
                                               let qq260 := qq232 + (qq242 + qq259) + qq252
                                               have qq261 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 4 qq260
                                                 (qq232 + (qq242 + (qq214 + qq256)) + qq252) qq46 qq258
                                               have qq262 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000 (Real.log 1)) _
                                                 (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq58 _ qq56 qq57
                                                 (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq57))
                                               have qq263 := HeckeWeil.Money.payRight _ _ _ qq232 _ (HeckeWeil.Money.payLeft _ _ _ qq259 _ qq262)
                                               have qq264 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 1 qq260
                                                 (qq232 + (HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000
                                                 (Real.log 1) + (qq56 + HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999969189151054052600251259617036269819691078044876800 qq57) + qq259) + qq252) qq57
                                                 (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq263)
                                               have qq266 := HeckeWeil.Money.payRight _ _ _ qq232 _
                                                 (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq259 _ qq242 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 _ qq62 qq256 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 _ _ qq61 _ qq207)))
                                               let qq267 := qq62 + qq256
                                               have qq268 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000 (Real.log 1)) _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq56 _ qq58 qq55
                                                 (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 qq55))
                                               have qq269 := HeckeWeil.Money.payRight _ _ _ qq232 _ (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq268)
                                               have qq270 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq266) (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq269)
                                               have qq277 := fun (qq271 : 0 < qq14) (qq272 : 0 < HeckeWeil.Money.NormLemma.qp 0 3) (qq273 : 0 ≤ qq5) => have qq276 := (fun (qq274 : qq5 ≤ 0) =>
                                                 have qq275 := (HeckeWeil.Money.DB.rpZeroPos _ _ qq272 qq273 qq274 :); (HeckeWeil.Money.absurdLe _ _ qq275 qq271 :) :); (HeckeWeil.Money.refuteLe _ _ qq276 :)
                                               have qq282 := HeckeWeil.Money.payRight _ _ _ qq250 _ (@HeckeWeil.Money.payRight 48666859453626339777143845949178538952386569830400 _ qq74 qq124 _
                                                 (@HeckeWeil.Money.payLeft 48666859453626339777143845949178538952386569830400 _ _ qq73 _ (@HeckeWeil.Money.payLeaf 0 48666859453626339777143845949178538952386569830400 _)))
                                               let qq283 := HeckeWeil.Money.scale 0 qq31 + qq160
                                               let qq284 := qq283 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 142864148928086804500463195184153565897687039999999999999999999999999999999999999999999999999999998736755193216156610301644298487062607334199839948800
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                               let qq285 := HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000
                                                 (Real.log 1) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000017856010507678940028403462985448358643464614707200 qq55 + qq58)
                                               let qq286 := qq285 + qq267
                                               let qq287 := qq232 + qq286
                                               have qq288 := HeckeWeil.Money.payRight _ _ _ qq287 _ (HeckeWeil.Money.payLeft _ _ _ qq284 _ qq282)
                                               have qq289 := HeckeWeil.Money.payLeaf 0 48666859453626339777143845949178538952386569830400 qq31
                                               have qq290 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 142864148928086804500463195184153565897687039999999999999999999999999999999999999999999999999999998736755193216156610301644298487062607334199839948800
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq160 _ qq289)
                                               have qq291 := HeckeWeil.Money.payRight _ _ _ qq287 _ (HeckeWeil.Money.payRight _ _ _ qq251 _ qq290)
                                               have qq292 := HeckeWeil.Money.payLeaf 48666859453626339777143845949178538952386569830400 48666859453626339777143845949178538952386569830400 qq72
                                               have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq292
                                               have qq294 := HeckeWeil.Money.payRight _ _ _ qq250 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq293)
                                               have qq295 := HeckeWeil.Money.payRight _ _ _ qq287 _ (HeckeWeil.Money.payLeft _ _ _ qq284 _ qq294)
                                               have qq298 := HeckeWeil.Money.payLeaf 149833131802627624232193107144356178868305919999999999999999999999999999999999999999999999999999998675133495324261810804163532559602246716355929702400 704574206945901042562566268727403408491806720000000000000000000000000000000000000000000000000000000047982450924195960621427660801086914018934784000000
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq298
                                               have qq300 := HeckeWeil.Money.payRight _ _ _ qq142 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq299)
                                               let qq301 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 97333718907252679554287691898357077904773139660800 qq72
                                               let qq302 := qq250 + (qq124 + qq301)
                                               let qq303 := qq302 + qq284
                                               have qq304 := HeckeWeil.Money.payLeft _ _ _ qq303 _ (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq300)
                                               let qq305 := qq116 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 149833131802627624232193107144356178868305919999999999999999999999999999999999999999999999999999998675133495324261810804163532559602246716355929702400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                               let qq306 := qq142 + qq305 + qq286 + qq303
                                               have qq307 := HeckeWeil.Money.payScale 70457420694590104256256626872740340849180672000000000000000000000000000000000000000000000000000000004798245092419596062142766080108691401893478400 10000 qq306
                                                 (qq287 + qq303) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq304
                                               have qq308 := HeckeWeil.Money.payLeft _ _ _ qq286 _
                                                 (@HeckeWeil.Money.payLeft 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 qq142 _ qq305 _
                                                 (@HeckeWeil.Money.payLeft 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 _ _ qq129 _
                                                 (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 _)))
                                               let qq309 := HeckeWeil.Money.scale 490153085973533807637303415471886696009175138304000000000000000000000000000000000000000000000000000066522869961305279805547308934626897595851184537600 1 + qq129
                                               let qq310 := qq309 + qq305 + qq286
                                               let qq311 := qq310 + qq303
                                               have qq312 := HeckeWeil.Money.payScale 70457420694590104256256626872740340849180672000000000000000000000000000000000000000000000000000000004798245092419596062142766080108691401893478400 6932 qq306 qq311 1
                                                 (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq308)
                                               have qq314 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                               have qq315 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq314
                                               have qq316 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq315
                                               have qq317 := HeckeWeil.Money.payRight _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq283 _ qq316)
                                               let qq318 := qq302 + (qq283 + (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                               let qq319 := qq310 + qq318
                                               have qq320 := HeckeWeil.Money.payScale 17439471304698096252497948630878120837119999999999999999999999999999999999999999999999999999999999845795311671894117468462438780159009684350566400 4096 qq319 qq311
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq310 _ qq317)
                                               have qq321 := HeckeWeil.Money.payLeaf 149833131802627624232193107144356178868305919999999999999999999999999999999999999999999999999999998675133495324261810804163532559602246716355929702400 331733623157967186915015978856563614563696639999999999999999999999999999999999999999999999999999997066718418622769902485092510476184682215716474060800
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq321
                                               have qq323 := HeckeWeil.Money.payRight _ _ _ qq309 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq322)
                                               have qq324 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq323)
                                               let qq325 := qq309 + (qq116 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 481566754960594811147209086000919793432002559999999999999999999999999999999999999999999999999999995741851913947031713289256043035786928932072403763200
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq286
                                               have qq326 := HeckeWeil.Money.payScale 17439471304698096252497948630878120837119999999999999999999999999999999999999999999999999999999999845795311671894117468462438780159009684350566400 19022 qq319
                                                 (qq325 + qq318) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq324
                                               have qq328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq31) _ (HeckeWeil.Money.payRight _ _ _ qq139 _ qq154)
                                               have qq329 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq328
                                               have qq330 := HeckeWeil.Money.payRight _ _ _ qq325 _ (HeckeWeil.Money.payRight _ _ _ qq302 _ qq329)
                                               have qq331 := HeckeWeil.Money.payLeft _ _ _ (qq139 + HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400 (Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq289
                                               have qq332 := HeckeWeil.Money.payLeft _ _ _
                                                 (HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948843519999999999999999999999999999999999999999999999999999999368377596608078305150822149243531303667099919974400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984594575527026300125629808518134909845539022438400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq331
                                               have qq333 := HeckeWeil.Money.payRight _ _ _ qq325 _ (HeckeWeil.Money.payRight _ _ _ qq302 _ qq332)
                                               have qq336 := HeckeWeil.Money.payLeaf 0 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq27
                                               have qq337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 481566754960594811147209086000919793432002559999999999999999999999999999999999999999999999999999995741851913947031713289256043035786928932072403763200
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq336
                                               have qq338 := HeckeWeil.Money.payLeft _ _ _ qq286 _ (HeckeWeil.Money.payRight _ _ _ qq309 _ qq337)
                                               have qq339 := HeckeWeil.Money.payLeft _ _ _ (qq302 + qq77) _ qq338
                                               have qq341 := HeckeWeil.Money.payLeft _ _ _ qq77 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ _ qq250 qq23
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq71 qq124 qq301 qq23
                                                 (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq23)))
                                               let qq342 := qq50 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 481566754960594811147209086000919793432002559999999999999999999999999999999999999999999999999999995741851913947031713289256043035786928932072403763200
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                               let qq343 := qq309 + qq342
                                               let qq344 := qq343 + qq286
                                               have qq345 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq24
                                               let qq346 := qq71 + qq301
                                               have qq347 := HeckeWeil.Money.payLeft _ _ _ qq346 _ (HeckeWeil.Money.payLeft _ _ _ qq249 _ qq345)
                                               have qq348 := HeckeWeil.Money.payRight _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq347)
                                               have qq350 := HeckeWeil.Money.payRight _ _ _ qq285 _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq256 qq62 qq15
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq101 qq63 qq15
                                                 (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq15)))
                                               have qq351 := HeckeWeil.Money.payLeft _ _ _ (qq67 + qq249 + qq346 + qq77) _ (HeckeWeil.Money.payRight _ _ _ qq343 _ qq350)
                                               have qq352 := HeckeWeil.Money.payLeft _ _ _ qq77 _
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq70 qq346 qq18
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq249 qq69 qq67 qq18
                                                 (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 _ qq68 _ qq18 qq239)))
                                               let qq353 := qq285 + qq64
                                               have qq354 := HeckeWeil.Money.payRight _ _ _ (qq343 + qq353) _ qq352
                                               have qq357 := HeckeWeil.Money.payLeft _ _ _ qq353 _
                                                 (@HeckeWeil.Money.payLeft 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 qq309 _ qq342 qq5
                                                 (@HeckeWeil.Money.payRight 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 qq129 _ _ qq5
                                                 (@HeckeWeil.Money.payRight 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 qq79 qq81 qq128 qq5 qq52)))
                                               have qq358 := HeckeWeil.Money.payLeft _ _ _ (qq70 + qq346 + qq77) _ qq357
                                               let qq360 := qq128 + qq81
                                               let qq361 := HeckeWeil.Money.scale 490153085973533807637303415471886696009175138304000000000000000000000000000000000000000000000000000066522869961305279805547308934626897595851184537600 1 + qq360
                                               let qq362 := qq361 + qq342
                                               have qq363 := HeckeWeil.Money.payRight _ _ _ (qq362 + qq353) _ (@HeckeWeil.Money.payLeft 48666859453626339777143845949178538952386569830400 _ _ qq77 qq72
                                                 (@HeckeWeil.Money.payRight 48666859453626339777143845949178538952386569830400 _ qq346 qq70 qq72
                                                 (@HeckeWeil.Money.payRight 48666859453626339777143845949178538952386569830400 _ qq301 qq71 qq72 qq293)))
                                               have qq364 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000 (Real.log 1)) _
                                                 (@HeckeWeil.Money.payLeft 48666859453626339777143845949178538952386569830400 _ _ qq58 qq55
                                                 (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000017856010507678940028403462985448358643464614707200 48666859453626339777143845949178538952386569830400 qq55))
                                               have qq365 := HeckeWeil.Money.payRight _ _ _ qq362 _ (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq364)
                                               let qq366 := qq70 + (qq71 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq73)) + qq77
                                               have qq368 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000 (Real.log 1)) _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 qq56 _ qq58 qq55
                                                 (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 qq55))
                                               let qq369 := qq50 + (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 704574206945901042562566268727403408491806719999999999999999999999999999999999999999999999999999999999315591470569620844283814851908375066548214169600
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                               let qq370 := HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1 + qq360 + qq369
                                               have qq371 := HeckeWeil.Money.payRight _ _ _ qq370 _ (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq368)
                                               let qq372 := HeckeWeil.Money.scale 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999910018039196863040907812122612392727562237771776000
                                                 (Real.log 1) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000066522869961305279805547308934626897595851184537600 qq55 + qq58) + qq64
                                               have qq373 := HeckeWeil.Money.payLeft _ _ _ qq372 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 _ qq361 qq369 _
                                                 (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 _ _ qq360 _
                                                 (@HeckeWeil.Money.payLeaf 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 _)))
                                               have qq374 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq371) (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq373)
                                               have qq375 := HeckeWeil.Money.payLeaf 481566754960594811147209086000919793432002559999999999999999999999999999999999999999999999999999995741851913947031713289256043035786928932072403763200 223007451985306231415357182726483615059804160000000000000000000000000000000000000000000000000000004257463677523537907555027771816121446134475810406400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq375
                                               have qq377 := HeckeWeil.Money.payRight _ _ _ qq361 _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq376)
                                               have qq378 := HeckeWeil.Money.payLeft _ _ _ qq366 _ (HeckeWeil.Money.payLeft _ _ _ qq372 _ qq377)
                                               let qq379 := qq362 + qq372 + qq366
                                               have qq380 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654720000000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 128 qq379
                                                 (qq361 + qq369 + qq372 + qq366) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq378
                                               have qq381 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq374 (HeckeWeil.Money.payNeg _ _ _ _ qq380)
                                               let qq382 := qq242 + qq64
                                               have qq383 := HeckeWeil.Money.payScale 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097746572300 340282366920938463463374607431768211456
                                                 (qq370 + qq382 + qq366) qq379 (qq55 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq381
                                               have qq384 := HeckeWeil.Money.payLeaf 62720845870867377585569207641823516735569919994879999999999999999999999999999999999999999999999999445404718972946804522673106652856754439404807684653427700 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097746572300 qq4
                                               have qq385 := HeckeWeil.Money.payRight _ _ _
                                                 (HeckeWeil.Money.scale 488410840254898602704370937481836042766520418304000000000000000000000000000000000000000000000000000033261434980652639902773654467313448797925592268800 1) _
                                                 (HeckeWeil.Money.payLeft _ _ _ qq81 _ qq384)
                                               have qq386 := HeckeWeil.Money.payLeft _ _ _ qq382 _ (HeckeWeil.Money.payLeft _ _ _ qq369 _ qq385)
                                               have qq391 := fun (qq387 : 0 < qq5) => have qq390 := (fun (qq388 : qq4 ≤ 0) => have qq389 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq388 :);
                                                 (HeckeWeil.Money.absurdLe _ _ qq389 qq387 :) :); (HeckeWeil.Money.refuteLe _ _ qq390 :)
                                               have qq394 := HeckeWeil.Money.payLeaf 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999861351179743236701130668276663214188609851201945600 48666859453626339777143845949178538952386569830400
                                                 (Real.log 1)
                                               have qq395 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payLeft _ _ _ qq59 _ qq394)
                                               let qq396 := qq82 + qq369
                                               have qq397 := HeckeWeil.Money.payLeft _ _ _ qq366 _ (HeckeWeil.Money.payRight _ _ _ qq396 _ qq395)
                                               have qq398 := HeckeWeil.Money.payLeaf 704574206945901042562566268727403408491806719999999999999999999999999999999999999999999999999999999999315591470569620844283814851908375066548214169600 48666859453626339777143845949178538952386569830400
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48666859453626339777143845949178538952386569830400
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq398
                                               have qq400 := HeckeWeil.Money.payRight _ _ _ qq82 _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq399)
                                               have qq401 := HeckeWeil.Money.payLeft _ _ _ qq366 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq400)
                                               have qq402 := HeckeWeil.Money.payScale 48666859453626339777143845949178538952386569830400 1 (qq396 + qq65 + qq366) (qq83 + qq366) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq401
                                               have qq403 := HeckeWeil.Money.payRight _ _ _ qq70 _ (@HeckeWeil.Money.payRight 48666859453626339777143845949178538952386569830400 _ qq74 qq71 _
                                                 (@HeckeWeil.Money.payLeft 48666859453626339777143845949178538952386569830400 _ _ qq73 _ (@HeckeWeil.Money.payLeaf 0 48666859453626339777143845949178538952386569830400 _)))
                                               have qq404 := HeckeWeil.Money.payRight _ _ _ qq83 _ (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq403)
                                               have qq410 := fun (qq2 : qq6 = qq7 → qq9 = qq10 → 0 < qq5 → qq4 ≤ qq9 → 0 < qq10) (qq11 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0))) (qq12 : qq10 ≤ qq4) (qq13 : qq15 < qq18) (qq19 : 0 < qq14) (qq20 : qq18 = Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + qq21)
                                                 (qq22 : qq23 ≤ qq24) (qq25 : qq26 ≤ qq27) (qq28 : qq4 ≤ qq9) (qq29 : qq9 = qq10) (qq30 : Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq31) (qq32 : HeckeWeil.Money.scale 4096 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq33 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                                 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq34 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq35 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq36 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq37 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq38 : HeckeWeil.Money.scale 10000 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq39 : Real.log 1 = 0) (qq40 : Real.log (Real.exp
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                 (qq41 : HeckeWeil.Money.scale 1
                                                 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                 (qq42 : qq26 = qq7) (qq43 : qq23 = HeckeWeil.Money.scale 90000 qq27) (qq44 : qq21 = -qq24) (qq45 : qq15 = -qq46) (qq47 : 0 < HeckeWeil.Money.NormLemma.qp 0 3) (qq48 : qq6 = qq7) =>
                                                 have qq90 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq84 qq89 (HeckeWeil.Money.weakenEq _ _ qq48) :); have qq99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq95
                                                 (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq98) (@HeckeWeil.Money.flipEq qq15 _ qq45) :); have qq110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq78 _ qq103) qq109
                                                 (HeckeWeil.Money.weakenEq _ _ qq44) :); have qq111 := (HeckeWeil.Money.stepLL _ _ _ qq90 (HeckeWeil.Money.stepLL _ _ _ qq99 qq110) :); have qq121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq119
                                                 (HeckeWeil.Money.payRight _ _ _ qq118 _ qq120) (HeckeWeil.Money.flipEq _ _ qq43) :); have qq136 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq131 qq135 (HeckeWeil.Money.flipEq _ _ qq42) :);
                                                 have qq152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq146 qq151 (@HeckeWeil.Money.flipEq _ _ qq41) :); have qq153 := (HeckeWeil.Money.stepLL _ _ _ qq121
                                                 (HeckeWeil.Money.stepLL _ _ _ qq136 qq152) :); have qq158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq150 qq157 (@HeckeWeil.Money.flipEq _ _ qq40) :);
                                                 have qq164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq163
                                                 (@HeckeWeil.Money.payZero 15680211467716844396392301910455879183892479999999999999999999999999999999999999999999999999999999812684320289610361353524430714035649657464632115200 _)
                                                 (HeckeWeil.Money.weakenEq _ _ qq39) :); have qq183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq168 qq182 (@HeckeWeil.Money.weakenEq _ _ qq37) :); have qq184 := (HeckeWeil.Money.stepLL _ _ _ qq158
                                                 (HeckeWeil.Money.stepLL _ _ _ qq164 qq183) :); have qq194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq167 _ qq181)
                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq190 qq193) (@HeckeWeil.Money.weakenEq _ _ qq36) :); have qq205 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                 (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999938378302108105200502519234072539639382156089753600 qq174 qq175 _ _ qq173)
                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq201 qq204) (@HeckeWeil.Money.weakenEq _ _ qq35) :); have qq227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq200 _ qq209) qq226
                                                 (@HeckeWeil.Money.weakenEq _ _ qq34) :); have qq236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq217 _ qq225) qq235 (@HeckeWeil.Money.weakenEq _ _ qq33) :);
                                                 have qq237 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq194 qq205) (HeckeWeil.Money.stepLL _ _ _ qq227 qq236) :); have qq238 := (HeckeWeil.Money.stepLL _ _ _
                                                 (HeckeWeil.Money.stepLL _ _ _ qq111 qq153) (HeckeWeil.Money.stepLL _ _ _ qq184 qq237) :); have qq254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq244
                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq248 qq253) (@HeckeWeil.Money.weakenEq qq18 _ qq20) :); have qq313 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq307 qq312 qq38 :);
                                                 have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq320 qq326 qq32 :); have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq330 qq333 qq30 :); have qq340 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                 (@HeckeWeil.Money.payRight 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 _ _ qq325 qq26
                                                 (@HeckeWeil.Money.payRight 627208458708673775855692076418235167355699199999999999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048077824000000 qq77 _ qq302 qq26 qq134)) qq339 qq25 :);
                                                 have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq344 _ qq341) qq348 qq22 :); have qq355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq351 qq354 qq13 :);
                                                 have qq356 := (HeckeWeil.Money.stepLT _ _ _ qq340 (HeckeWeil.Money.stepLT _ _ _ qq349 qq355) :); have qq405 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq397
                                                 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq402 qq404) qq11 :); have qq409 := (fun (qq49 : 0 ≤ qq5) => have qq265 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq261 qq264 (@HeckeWeil.Money.weakenEq _ _
                                                 (@HeckeWeil.Money.DB.rpQ qq5 0 3 qq49)) :); have qq278 := (HeckeWeil.Money.protectCut _ qq277 qq19 qq47 qq49 :); have qq279 := (HeckeWeil.Money.weakenEq _ _
                                                 (HeckeWeil.Money.DB.mulLogP _ _ qq278) :); have qq280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq263) qq270 qq279 :);
                                                 have qq281 := (HeckeWeil.Money.stepLL _ _ _ qq254 (HeckeWeil.Money.stepLL _ _ _ qq265 qq280) :); have qq296 := (HeckeWeil.Money.DB.mulLogP _ _ (qq2 qq48 qq29 qq278 qq28) :);
                                                 have qq297 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq288 qq291) qq295 (HeckeWeil.Money.flipEq _ _ qq296) :); have qq335 := (HeckeWeil.Money.stepTL _ _ _
                                                 (HeckeWeil.Money.stepLT _ _ _ qq297 qq313) (HeckeWeil.Money.stepLL _ _ _ qq327 qq334) :); have qq359 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                 (@HeckeWeil.Money.payZero 627208458708673775855692076418235167355699199948799999999999999999999999999999999999999999999999994454047189729468045226731066528567544394048076846534277 _) qq358 qq278 :);
                                                 have qq367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq363 (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq365) (@HeckeWeil.Money.Bridge.cmpLe _ qq10 qq72 (@HeckeWeil.Money.Bridge.right qq10) _ qq4 qq55
                                                 (@HeckeWeil.Money.Bridge.right qq4) (qq2 qq48 qq29 qq278 qq28) qq12) :); have qq392 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq4) 128
                                                 (HeckeWeil.Money.protectCut _ qq391 qq278) :); have qq393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq383 (HeckeWeil.Money.payLeft _ _ _ qq366 _ qq386) qq392 :);
                                                 have qq406 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq359 qq367) (HeckeWeil.Money.stepLT _ _ _ qq393 qq405) :); have qq407 := (HeckeWeil.Money.stepTT _ _ _
                                                 (HeckeWeil.Money.stepLT _ _ _ qq281 qq335) (HeckeWeil.Money.stepTT _ _ _ qq356 qq406) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq238 qq407) :) :);
                                                 (HeckeWeil.Money.refuteLe _ _ qq409 :)
                                               let qq416 := HeckeWeil.Money.scale 100 qq10 + HeckeWeil.Money.scale 100 qq9
                                               let qq417 := qq7 + qq79 + qq416
                                               have qq418 := HeckeWeil.Money.payScale 1 1 qq417 (qq7 + qq6 + qq416) qq5 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payRight 1 qq79 qq6 qq7 qq5 (@HeckeWeil.Money.payLeaf 0 1 qq5)))
                                               have qq419 := HeckeWeil.Money.payScale 1 100 qq417 (HeckeWeil.Money.scale 200 qq4 + qq79 + qq416) qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq416 qq4 (@HeckeWeil.Money.payLeft 100 qq7 _ qq79 qq4
                                                 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                               have qq421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq10) _ (HeckeWeil.Money.payLeaf 0 100 qq9)
                                               have qq422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq79) _ qq421
                                               have qq423 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq9) _ (HeckeWeil.Money.payLeaf 100 100 qq10)
                                               have qq424 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4 + qq79) _ qq423
                                               have qq426 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq4 + qq79 + (HeckeWeil.Money.scale 200 qq10 + HeckeWeil.Money.scale 0 qq9))
                                               have qq427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4) _ (HeckeWeil.Money.payLeaf 0 1 qq5)
                                               have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq10 + HeckeWeil.Money.scale 0 qq9) _ qq427
                                               have qq434 := fun (qq411 : qq6 = qq7) (qq412 : qq9 = qq10) (qq413 : 0 < qq5) (qq414 : qq4 ≤ qq9) => have qq420 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq418 qq419
                                                 (HeckeWeil.Money.weakenEq _ _ qq411) :); have qq425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq422 qq424 (HeckeWeil.Money.weakenEq _ _ qq412) :);
                                                 have qq429 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq426 qq428 qq413 :); have qq430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq4
                                                 (@HeckeWeil.Money.payLeft 100 qq7 _ qq6 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4))) (@HeckeWeil.Money.payRight 100 _ qq416 _ qq9 qq421) qq414 :); have qq433 := (fun (qq415 : qq10 ≤ 0) =>
                                                 have qq431 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq10 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq10 qq423) (@HeckeWeil.Money.payZero 100 _) qq415) qq430 :);
                                                 have qq432 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq420 qq425) (HeckeWeil.Money.stepTL _ _ _ qq429 qq431) :); (HeckeWeil.Money.crash _ qq432 :) :);
                                                 (HeckeWeil.Money.refuteLe _ _ qq433 :)
                                               have qq435 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                               have qq445 := fun (qq436 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq437 : HeckeWeil.Money.scale 10000 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq439 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                 (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                 (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq436 :); have qq440 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                 (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                 (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq437 :); have qq444 := (fun (qq438 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                 have qq442 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq441 qq438 :);
                                                 have qq443 := (HeckeWeil.Money.stepTT _ _ _ qq439 (HeckeWeil.Money.stepTL _ _ _ qq440 qq442) :); (HeckeWeil.Money.crash _ qq443 :) :); (HeckeWeil.Money.refuteLe _ _ qq444 :)
                                               have qq446 := HeckeWeil.Money.protectCut _ qq445 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                               have qq447 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                 (HeckeWeil.Money.Bridge.dyadic _ _ _ qq435 1) HeckeWeil.Money.DB.onePos qq446
                                               have qq451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq9) _ (HeckeWeil.Money.payLeaf 0 1 qq10)
                                               have qq452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq451
                                               have qq453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq10) _ (HeckeWeil.Money.payLeaf 1 1 qq9)
                                               have qq454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq453
                                               have qq459 := fun (qq448 : qq9 = qq10) (qq449 : qq9 ≤ qq4) => have qq455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq452 qq454 (HeckeWeil.Money.flipEq _ _ qq448) :); have qq458 := (fun
                                                 (qq450 : qq4 < qq10) => have qq456 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq9 qq4 qq454 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq449) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq10 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq452 qq450) :);
                                                 (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq455 qq456) :) :); (HeckeWeil.Money.refuteLt _ _ qq458 :)
                                               have qq460 := HeckeWeil.Money.NormLemma.ticomm qq8 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                               have qq461 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                               have qq462 := HeckeWeil.Money.DB.rpPos _ qq8 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                               have qq463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq8 qq8 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq8)))
                                               have qq464 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq463
                                               have qq465 := HeckeWeil.Money.Translate.yes _ _ qq464 (Param.r_eq u.base)
                                               have qq466 := HeckeWeil.Money.DB.logPosLe _ _ qq462 (HeckeWeil.Money.flipEq _ _ qq465)
                                               have qq467 := HeckeWeil.Money.protectCut _ qq459 (HeckeWeil.Money.DB.rpLog _ _ _ qq460 qq461) qq466
                                               have qq474 := fun (qq470 : qq5 ≤ 0) => have qq473 := (fun (qq471 : 0 < qq4) => have qq472 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq471 :);
                                                 (HeckeWeil.Money.absurdLt _ _ qq472 qq470 :) :); (HeckeWeil.Money.refuteLt _ _ qq473 :)
                                               have qq477 := fun (qq468 : 0 < qq4) => have qq476 := (fun (qq469 : qq5 ≤ 0) => HeckeWeil.Money.badPair _ _ qq468 (HeckeWeil.Money.protectCut _ qq474 qq469) :);
                                                 (HeckeWeil.Money.refuteLe _ _ qq476 :)
                                               have qq483 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                               have qq487 := fun (qq478 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq479 : HeckeWeil.Money.scale 10000 (Real.log
                                                 (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq481 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                 (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                 (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq478 :); have qq482 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                 (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                 (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq479 :); have qq486 := (fun (qq480 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                 have qq484 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq483 qq480 :);
                                                 have qq485 := (HeckeWeil.Money.stepTT _ _ _ qq481 (HeckeWeil.Money.stepTT _ _ _ qq482 qq484) :); (HeckeWeil.Money.crash _ qq485 :) :); (HeckeWeil.Money.refuteLt _ _ qq486 :)
                                               have qq488 := HeckeWeil.Money.protectCut _ qq487 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                               have qq489 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                 (HeckeWeil.Money.Bridge.dyadic _ _ _ qq435 2) HeckeWeil.Money.DB.onePos qq488
                                               have qq490 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                               have qq491 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                 (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                               have qq492 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq491
                                               have qq493 := HeckeWeil.Money.NormLemma.tr _ _ _ qq492 (@HeckeWeil.Money.NormLemma.ti1' _)
                                               have qq494 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq493
                                               have qq495 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq494) (HeckeWeil.Money.NormLemma.rr qq8)
                                               have qq496 := HeckeWeil.Money.Translate.yes _ _ qq495 (Param.t_big u.base)
                                               have qq497 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq496
                                               have qq498 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq10) _ _ _ (HeckeWeil.Money.Bridge.right qq4) (HeckeWeil.Money.DB.mulPP _ _ qq489 qq497) qq467
                                               have qq499 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 3) (HeckeWeil.Money.protectCut _ qq477 qq498)
                                               have qq500 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq14) qq499
                                               have qq501 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                               have qq502 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                               have qq503 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                               have qq504 := HeckeWeil.Money.NormLemma.tr _ _ _ qq501 (HeckeWeil.Money.NormLemma.tr _ _ _ qq502 qq503)
                                               have qq505 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq504
                                               have qq506 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq505
                                               have qq507 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                               have qq508 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq506 qq507)
                                               have qq509 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq508
                                               have qq510 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                               have qq511 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq509 qq510) (HeckeWeil.Money.NormLemma.rr qq17)
                                               have qq512 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 * qq17) _ (HeckeWeil.Money.Translate.rdiv (2 * C0) qq16) qq511
                                               have qq513 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 4))
                                               have qq514 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
                                               have qq515 := HeckeWeil.Money.NormLemma.tr _ _ _ qq514 (HeckeWeil.Money.NormLemma.qp_inv 3 0)
                                               have qq516 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq515
                                               have qq517 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 3)
                                               have qq518 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 4) (HeckeWeil.Money.NormLemma.tr _ _ _ qq516 qq517)
                                               have qq519 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq5 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _ (@HeckeWeil.Money.NormLemma.rr qq4)
                                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq518
                                               have qq520 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq519)
                                               have qq521 := HeckeWeil.Money.NormLemma.tr _ _ _ qq520 (@HeckeWeil.Money.NormLemma.ti1' _)
                                               have qq522 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq4 * 100) (1 / 4)))) _ qq513 qq521
                                               have qq523 := HeckeWeil.Money.Translate.r_le (bevelV u) (mistV u) _ _ qq512 qq522
                                               have qq525 := HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 qq17
                                               have qq526 := HeckeWeil.Money.stepTL _ _ _ qq462 (HeckeWeil.Money.flipEq _ _ qq465)
                                               have qq527 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                 (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _ (HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
                                               have qq528 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq527 (HeckeWeil.Money.NormLemma.rr (P u))
                                               have qq529 := HeckeWeil.Money.Translate.yes _ _ qq528 (@And.left _ _ (@P_bounds u))
                                               have qq530 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq526) qq529
                                               have qq531 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                               have qq532 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                               have qq533 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq531 qq532)
                                               have qq534 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq533
                                               have qq535 := HeckeWeil.Money.NormLemma.tr _ _ _ qq534 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                               have qq536 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) qq535
                                               have qq537 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq536 (HeckeWeil.Money.NormLemma.rr qq16)
                                               have qq538 := HeckeWeil.Money.Translate.yes _ _ qq537 (@And.left _ _ (@rows_boundsV u))
                                               have qq539 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq530) qq538
                                               have qq540 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq16) qq539
                                               have qq541 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos qq525 qq540)
                                               have qq542 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq530) qq538
                                               have qq543 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq526) qq529
                                               have qq544 := HeckeWeil.Money.DB.logPosLe _ _ qq526 (HeckeWeil.Money.weakenEq _ _ qq465)
                                               have qq545 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                               have qq546 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
                                               have qq547 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
                                               have qq548 := HeckeWeil.Money.LogConst.splitLog 199999999999999999999 95367431640624 1 2097151 rfl
                                               have qq549 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                               have qq551 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq477 qq498)
                                               have qq552 := fun (qq1 : ¬bevelV u ≤ mistV u) => have qq524 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq523 qq1) :); have qq550 := (HeckeWeil.Money.protectCut _ qq410
                                                 (HeckeWeil.Money.protectCut _ qq434) qq447 qq467 (HeckeWeil.Money.DB.logPosLt _ _ qq500 qq524) qq499 qq541 qq542 qq543 qq544 (HeckeWeil.Money.DB.rpLog _ _ _ qq460 qq461)
                                                 (@HeckeWeil.Money.DB.logPosLe _ qq8 (@Real.exp_pos _) qq496) qq545 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                 (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) qq546 qq547 qq548 HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) qq549 (HeckeWeil.Money.DB.powLog qq3 100)
                                                 (HeckeWeil.Money.DB.powLog (P u) 90000) (Real.log_inv qq16) (Real.log_inv qq14) (HeckeWeil.Money.NormLemma.qp_pos 0 3) (HeckeWeil.Money.DB.mulScale 99 0 qq4) :);
                                                 (HeckeWeil.Money.badPair _ _ qq550 qq551 :)
                                               exact Classical.byContradiction qq552)))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _
     have qq1 := @Tape.fullR (ActDataV.script D) S t
     have qq2 := @instFThOfFlagTheory (Tape.Cut t) qqi1
     have qq3 := @CutAPI.cuts instCutAPI (F (Tape.Cut t)) (instFlagsF (Tape.Cut t))
     have qq4 := @Levels.Supports.spread_eq _ _ _ qq3 _ h _ (@Tape.ht_bot _ _ _ qqi2)
     let qq5 := fundV u s * mistV u ^ 2
     have qq6 := _root_.id (@congrArg _ Prop _ _ (fun _a => _a ≤ qq5) qq4)
     have qq7 := @congrArg _ Prop _ _ (fun _a => Levels.lo (ribbonV u) * _a + ∑ i, Levels.jump (ribbonV u) i * Tape.ht t (cut (Levels.round (ribbonV u) Y) ((ribbonV u).val (Fin.succ i))) ≤ qq5) (@Tape.ht_top _ _ _ qqi2)
     have qq8 := @mul_zero ℝ instMulZeroClassOfSemiring (Levels.lo (ribbonV u))
     have qq9 := @congrArg _ Prop _ _ (fun _a => _a + ∑ i, Levels.jump (ribbonV u) i * Tape.ht t (cut (Levels.round (ribbonV u) Y) ((ribbonV u).val (Fin.succ i))) ≤ qq5) qq8
     have qq10 := @zero_add ℝ Real.instAddMonoid.toAddZeroClass (∑ i, Levels.jump (ribbonV u) i * Tape.ht t (cut (Levels.round (ribbonV u) Y) ((ribbonV u).val (Fin.succ i))))
     have qq11 := _root_.id (@congrArg _ Prop _ _ (fun _a => _a ≤ qq5) qq10)
     have qq16 := fun (qq12 : Fin (ribbonV u).n) (qq13 : qq12 ∈ Finset.univ) => have qq14 := (@congrArg _ ℝ _ _ (Tape.ht t) (@Levels.cut_round (ribbonV u) _ _ qq3 Y qq12) :);
       (@congrArg _ ℝ _ _ (HMul.hMul (Levels.jump (ribbonV u) qq12)) qq14 :)
     have qq17 := @congrArg _ (ℝ → Prop) _ _ LE.le (Finset.sum_congr rfl qq16)
     have qq18 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
     have qq21 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     have qq24 := fun (qq19 : Fin (ribbonV u).n) (qq20 : qq19 ∈ Finset.univ) => have qq22 := (@SourceV.ht qqi1 _ _ _ _ qqi2 _ hm _ _ _ _ _ _ hs (LT.lt.le (@WorkshopV.pos u D s W)) ((ribbonV u).val (Fin.succ qq19)) :);
       (@mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ qq21 qq22 (LT.lt.le (Levels.jump_pos (ribbonV u) qq19)) :)
     have qq25 := @Finset.sum_mul (Fin (ribbonV u).n) ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring Finset.univ (Levels.jump (ribbonV u)) s
     have qq26 := @congrArg _ Prop _ _ (fun _a => _a ≤ qq5) (Eq.symm qq25)
     have qq27 := @congrArg _ Prop _ _ (fun _a => _a * s ≤ qq5) (Levels.sum_jump (ribbonV u))
     have qq28 := @congrArg _ Prop _ _ (fun _a => (Levels.hi (ribbonV u) - _a) * s ≤ qq5) (ribbon_loV u)
     have qq29 := @congrArg _ Prop _ _ (fun _a => (_a - -C0) * s ≤ qq5) (ribbon_hiV u)
     have qq30 := @sub_neg_eq_add ℝ AddCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid C0 C0
     have qq31 := @congrArg _ Prop _ _ (fun _a => _a * s ≤ qq5) qq30
     let qq34 := Real.log (Nat.cast (Param.r u.base))
     let qq35 := HeckeWeil.Money.NormLemma.qp 99 0 * qq34
     let qq36 := HeckeWeil.Money.scale 1 qq35
     let qq37 := HeckeWeil.Money.scale 100 qq34
     let qq38 : ℝ := Nat.cast u.base.t
     let qq39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq38)
     let qq40 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq38
     let qq44 := qq35 ^ 4
     let qq45 := qq44 * s
     let qq46 := Real.log qq45
     let qq47 := Real.log qq44
     let qq50 := qq35 ^ HeckeWeil.Money.NormLemma.qp 0 3
     let qq51 := qq50⁻¹
     let qq52 := qq51 ^ 2
     let qq53 := Real.log (qq52 * qq45)
     let qq54 := Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * s)
     let qq56 := Real.log qq52
     let qq61 := Real.log qq38
     let qq74 := Real.log qq35
     let qq76 := Real.log qq51
     let qq78 := Real.log qq50
     let qq81 := HeckeWeil.Money.scale 40960000 qq56
     let qq82 := HeckeWeil.Money.scale 40960000 qq46
     let qq83 := HeckeWeil.Money.scale 40960000 qq47 + qq82
     let qq84 := qq81 + qq83
     let qq85 := HeckeWeil.Money.scale 81920000 qq76
     have qq86 := HeckeWeil.Money.payLeft _ _ _ qq85 _ (HeckeWeil.Money.payLeaf 81920000 81920000 qq78)
     have qq87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq86
     let qq88 := Real.log qq34
     let qq89 := HeckeWeil.Money.scale 143360000 qq88
     let qq90 := HeckeWeil.Money.scale 163840000 qq74
     let qq91 := HeckeWeil.Money.scale 286720000 (Real.log 1) + (qq89 + qq90)
     let qq92 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq91
     have qq93 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payLeft _ _ _ qq84 _ qq87)
     let qq94 := HeckeWeil.Money.scale 40960000 qq53
     let qq95 := HeckeWeil.Money.scale 40960000 (Real.log s) + (qq94 + HeckeWeil.Money.scale 40960000 qq54)
     let qq96 := Real.log qq40
     let qq97 := HeckeWeil.Money.scale 143360000 qq96
     let qq98 := HeckeWeil.Money.scale 143360000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq97
     let qq99 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + qq98
     let qq100 := qq95 + qq99
     let qq101 := HeckeWeil.Money.scale 143360000 qq61
     let qq102 := qq101 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
     let qq103 := qq100 + (qq102 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq104 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq93)
     have qq105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 qq78) _ (HeckeWeil.Money.payLeaf 81920000 81920000 qq76)
     have qq106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq105
     have qq107 := HeckeWeil.Money.payRight _ _ _ qq92 _ (HeckeWeil.Money.payLeft _ _ _ qq84 _ qq106)
     let qq109 := HeckeWeil.Money.scale 163840000 qq78 + qq85
     let qq110 := HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq109
     have qq111 := HeckeWeil.Money.payRight _ _ _ qq110 _ (@HeckeWeil.Money.payLeft 40960000 qq81 _ qq83 qq56 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq56))
     have qq112 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq111)
     have qq114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 163840000 _ qq90 qq89 qq74 (@HeckeWeil.Money.payLeaf 0 163840000 qq74))
     have qq115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq114
     let qq116 := HeckeWeil.Money.scale 81920000 qq56
     let qq117 := qq110 + (qq116 + qq83)
     have qq118 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq115)
     let qq119 := qq89 + HeckeWeil.Money.scale 0 qq74
     let qq120 := HeckeWeil.Money.scale 286720000 (Real.log 1) + qq119
     let qq121 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq120
     have qq122 := HeckeWeil.Money.payScale 40960000 4 (qq121 + qq117 + qq103) (qq92 + qq117 + qq103) qq74 qq118
     have qq123 := HeckeWeil.Money.payRight _ _ _ qq110 _ (@HeckeWeil.Money.payRight 40960000 qq83 _ qq116 qq47 (@HeckeWeil.Money.payLeft 40960000 _ _ qq82 qq47 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq47)))
     have qq124 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payRight _ _ _ qq121 _ qq123)
     let qq127 := HeckeWeil.Money.scale 81920000 qq47
     let qq128 := qq116 + (qq127 + qq82)
     let qq129 := qq110 + qq128
     have qq130 := HeckeWeil.Money.payLeaf 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1433600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq130
     have qq132 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq131)
     let qq133 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq120 + qq129
     let qq134 := qq133 + qq103
     have qq135 := HeckeWeil.Money.payScale 143360000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq134 (qq121 + qq129 + qq103) 1 (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq132)
     have qq136 := HeckeWeil.Money.payLeaf 143360000 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq136
     have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1) _ qq137
     have qq139 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq138)
     have qq140 := HeckeWeil.Money.payScale 143360000 1 qq134 (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 286720000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq120 + qq129 + qq103) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq139)
     have qq142 := HeckeWeil.Money.payLeaf 143360000 143360000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ qq142
     have qq144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq143)
     have qq145 := HeckeWeil.Money.payRight _ _ _ qq133 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq144)
     have qq147 := HeckeWeil.Money.payLeaf 286720000 204800000 (Real.log 1)
     have qq148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq119 _ qq147)
     let qq149 := qq101 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))
     let qq150 := qq149 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq151 := HeckeWeil.Money.payLeft _ _ _ (qq100 + qq150) _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq148)
     have qq154 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (@HeckeWeil.Money.payRight 40960000 _ qq99 qq95 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq98 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
     let qq155 := HeckeWeil.Money.scale 491520000 (Real.log 1) + qq119
     let qq156 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq155 + qq129
     have qq157 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
     have qq158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq157
     have qq159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq158)
     let qq160 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + qq98
     let qq161 := qq95 + qq160
     have qq162 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq159)
     let qq163 := qq161 + qq150
     let qq164 := qq161 + (qq101 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 81920000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq165 := qq156 + qq164
     have qq166 := HeckeWeil.Money.payScale 40960000 1 (qq156 + qq163) qq165 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) qq162
     have qq167 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
     have qq168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq167
     have qq169 := HeckeWeil.Money.payRight _ _ _ (qq101 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 81920000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ qq168
     have qq170 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq169)
     have qq172 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468821430000 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq172
     have qq174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1) _ qq173
     have qq175 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq174)
     have qq176 := HeckeWeil.Money.payScale 40960000 21 qq165 (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq155 + qq129 + qq164) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq164 _ qq175)
     have qq177 := HeckeWeil.Money.payLeaf 491520000 40960000 (Real.log 1)
     have qq178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq119 _ qq177)
     have qq179 := HeckeWeil.Money.payLeft _ _ _ qq164 _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq178)
     have qq181 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq181
     have qq183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq182
     have qq184 := HeckeWeil.Money.payRight _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq183)
     let qq185 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 532480000 (Real.log 1) + qq119) + qq129
     let qq186 := qq161 + (qq149 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq187 := HeckeWeil.Money.payScale 40960000 10 (qq185 + qq163) (qq185 + qq186) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq185 _ qq184)
     have qq188 := HeckeWeil.Money.payLeaf 532480000 40960000 (Real.log 1)
     have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq119 _ qq188)
     have qq190 := HeckeWeil.Money.payLeft _ _ _ qq186 _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq189)
     have qq193 := HeckeWeil.Money.payLeaf 675840000 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq193
     have qq195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq194
     have qq196 := HeckeWeil.Money.payRight _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq195)
     let qq197 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 573440000 (Real.log 1) + qq119)
     let qq198 := qq197 + qq129
     let qq199 := qq161 + (qq149 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq200 := HeckeWeil.Money.payScale 143360000 1 (qq198 + qq199) (qq198 + (qq161 + (qq149 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 819200000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq198 _ qq196)
     have qq201 := HeckeWeil.Money.payLeaf 0 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq201
     have qq203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq202
     have qq204 := HeckeWeil.Money.payRight _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq203)
     have qq205 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq200 (HeckeWeil.Money.payRight _ _ _ qq198 _ qq204)
     have qq206 := HeckeWeil.Money.payRight _ _ _ qq197 _ (@HeckeWeil.Money.payLeft 143360000 qq110 _ qq128 _ (@HeckeWeil.Money.payLeft 143360000 _ _ qq109 _ (@HeckeWeil.Money.payLeaf 143360000 143360000 _)))
     let qq208 := HeckeWeil.Money.scale 430080000 (Real.log 1) + qq119
     have qq209 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq209
     have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1) _ qq210
     let qq212 := HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq109
     let qq213 := qq212 + qq128
     have qq214 := HeckeWeil.Money.payLeft _ _ _ qq213 _ (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq211)
     let qq215 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq208
     let qq216 := qq215 + qq213
     have qq217 := HeckeWeil.Money.payScale 143360000 2 (qq216 + qq199)
       (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq208 + qq213 + qq199) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq214)
     have qq218 := HeckeWeil.Money.payLeaf 430080000 143360000 (Real.log 1)
     have qq219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469681590000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq119 _ qq218)
     have qq220 := HeckeWeil.Money.payLeft _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq213 _ qq219)
     have qq221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 675840000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq201
     have qq222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq221
     have qq223 := HeckeWeil.Money.payRight _ _ _ qq161 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq222)
     have qq225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log s)) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq94 qq54 (@HeckeWeil.Money.payLeaf 0 40960000 qq54))
     let qq226 := qq149 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq227 := HeckeWeil.Money.payLeft _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq160 _ qq225)
     let qq228 := HeckeWeil.Money.scale 0 qq54
     have qq229 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
     have qq230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log s) + (qq94 + qq228)) _ (HeckeWeil.Money.payLeft _ _ _ qq98 _ qq229)
     have qq231 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payLeft _ _ _ qq226 _ qq230)
     have qq232 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log s)
     have qq233 := HeckeWeil.Money.payLeft _ _ _ (qq94 + qq228) _ qq232
     have qq234 := HeckeWeil.Money.payLeft _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq99 _ qq233)
     have qq235 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq231 (HeckeWeil.Money.payRight _ _ _ qq216 _ qq234)
     have qq239 := HeckeWeil.Money.payLeft _ _ _ (qq127 + HeckeWeil.Money.scale 0 qq46) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq56)
     have qq240 := HeckeWeil.Money.payRight _ _ _ qq215 _ (HeckeWeil.Money.payRight _ _ _ qq212 _ qq239)
     let qq241 := HeckeWeil.Money.scale 81920000 (Real.log s) + (qq94 + qq228) + qq99 + qq226
     have qq242 := HeckeWeil.Money.payRight _ _ _ qq212 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq116 qq46 (@HeckeWeil.Money.payRight 40960000 _ qq82 qq127 qq46 (@HeckeWeil.Money.payLeaf 0 40960000 qq46)))
     have qq243 := HeckeWeil.Money.payLeft _ _ _ qq241 _ (HeckeWeil.Money.payRight _ _ _ qq215 _ qq242)
     have qq244 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq241 _ qq240) qq243
     have qq245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log s)) _ (@HeckeWeil.Money.payLeft 40960000 qq94 _ qq228 qq53 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq53))
     have qq246 := HeckeWeil.Money.payLeft _ _ _ qq226 _ (HeckeWeil.Money.payLeft _ _ _ qq99 _ qq245)
     let qq247 := qq215 + (qq212 + (qq81 + (qq127 + HeckeWeil.Money.scale 0 qq46)))
     have qq249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq46) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq47)
     have qq250 := HeckeWeil.Money.payRight _ _ _ qq212 _ (HeckeWeil.Money.payRight _ _ _ qq81 _ qq249)
     let qq251 := HeckeWeil.Money.scale 40960000 (Real.log s) + (HeckeWeil.Money.scale 81920000 qq53 + qq228)
     let qq252 := qq251 + qq99
     let qq253 := qq252 + qq226
     have qq254 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payRight _ _ _ qq215 _ qq250)
     have qq255 := HeckeWeil.Money.payRight _ _ _ qq247 _ (@HeckeWeil.Money.payLeft 40960000 qq252 _ qq226 _ (@HeckeWeil.Money.payLeft 40960000 qq251 _ qq99 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ qq232)))
     have qq256 := HeckeWeil.Money.payRight _ _ _ qq212 _ (@HeckeWeil.Money.payRight 40960000 _ qq83 qq81 qq46 (@HeckeWeil.Money.payRight 40960000 _ qq82 _ qq46 (@HeckeWeil.Money.payLeaf 0 40960000 qq46)))
     have qq257 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payRight _ _ _ qq215 _ qq256)
     have qq259 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (@HeckeWeil.Money.payRight 81920000 _ _ qq215 qq78 (@HeckeWeil.Money.payLeft 81920000 _ qq212 qq84 qq78 (@HeckeWeil.Money.payRight 81920000 _ qq109 _ qq78 qq86)))
     let qq260 := HeckeWeil.Money.scale 81920000 qq78 + qq85
     let qq261 := HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq260 + qq84
     let qq262 := qq215 + qq261 + qq253
     have qq263 := HeckeWeil.Money.payScale 20480000 4 qq262 (qq215 + (qq212 + qq84) + qq253) qq78 qq259
     have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 20480000 _ _ qq89 qq74 (@HeckeWeil.Money.payLeaf 0 20480000 qq74))
     have qq265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq264
     have qq266 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payLeft _ _ _ qq261 _ qq265)
     let qq267 := HeckeWeil.Money.scale 20480000 qq74
     have qq268 := HeckeWeil.Money.payScale 20480000 1 qq262 (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 430080000 (Real.log 1) + (qq89 + qq267)) + qq261 + qq253) qq74 qq266
     have qq271 := HeckeWeil.Money.payLeaf 143360000 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq272 := HeckeWeil.Money.payLeft _ _ _ qq84 _ (HeckeWeil.Money.payLeft _ _ _ qq260 _ qq271)
     have qq273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 430080000 (Real.log 1) + (HeckeWeil.Money.scale 0 qq88 + qq267))) _ qq272
     have qq274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 143360000 _ qq89 qq267 qq88 (@HeckeWeil.Money.payLeaf 0 143360000 qq88))
     have qq275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq274
     have qq276 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payLeft _ _ _ qq261 _ qq275)
     have qq277 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq253 _ qq273) qq276
     have qq278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq88) _ (HeckeWeil.Money.payLeaf 20480000 143360000 qq74)
     have qq279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log 1)) _ qq278
     have qq280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq279
     let qq281 := HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq260 + qq84
     have qq282 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payLeft _ _ _ qq281 _ qq280)
     have qq288 := fun (qq283 : 0 < qq44) (qq284 : 0 ≤ qq35) => have qq287 := (fun (qq285 : qq35 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 3 qq284 qq285) qq283 :); (HeckeWeil.Money.refuteLe _ _ qq287 :)
     have qq291 := HeckeWeil.Money.payLeaf 0 143360000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq97 _ qq291)
     let qq293 := HeckeWeil.Money.scale 0 qq61 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq294 := HeckeWeil.Money.payLeft _ _ _ qq293 _ (HeckeWeil.Money.payRight _ _ _ qq251 _ qq292)
     let qq295 := HeckeWeil.Money.scale 430080000 (Real.log 1) + (HeckeWeil.Money.scale 0 qq88 + qq90)
     let qq296 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq281
     have qq297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _
       (HeckeWeil.Money.payLeaf 0 143360000 qq61)
     have qq298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq297
     have qq299 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payRight _ _ _ qq252 _ qq298)
     have qq300 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq296 _ qq294) qq299
     have qq301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 143360000 143360000 qq96)
     have qq302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ qq301
     have qq303 := HeckeWeil.Money.payLeft _ _ _ qq293 _ (HeckeWeil.Money.payRight _ _ _ qq251 _ qq302)
     have qq307 := HeckeWeil.Money.payLeaf 0 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1
     have qq308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq307
     have qq309 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq308)
     let qq310 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 286720000 qq96)
     let qq311 := qq251 + qq310
     let qq312 := qq311 + qq293
     let qq313 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq281 + qq312
     have qq314 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998546643812 6931 qq313 (qq296 + qq312) 1 (HeckeWeil.Money.payLeft _ _ _ qq312 _ qq309)
     have qq315 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985469394870000 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985466438120000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq315
     have qq317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq316
     have qq318 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq317)
     let qq319 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970935832990000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq281 + qq312
     have qq320 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998546643812 10000 qq313 qq319 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq312 _ qq318)
     have qq323 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985468534710000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq323
     have qq325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq324
     have qq326 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq325)
     let qq327 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq281 + qq312
     have qq328 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998546853471 10000 qq327 qq319 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq312 _ qq326)
     have qq329 := HeckeWeil.Money.payLeaf 0 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1
     have qq330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq329
     have qq331 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq330)
     let qq332 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq281
     have qq333 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998546853471 6932 qq327 (qq332 + qq312) 1 (HeckeWeil.Money.payLeft _ _ _ qq312 _ qq331)
     have qq335 := HeckeWeil.Money.payRight _ _ _ qq332 _ (@HeckeWeil.Money.payRight 143360000 _ qq293 qq311 _ (@HeckeWeil.Money.payLeft 143360000 _ _ _ _ (@HeckeWeil.Money.payRight 143360000 _ _ _ _ qq143)))
     have qq336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _
       (HeckeWeil.Money.payLeaf 0 143360000 qq61)
     have qq337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq336
     have qq338 := HeckeWeil.Money.payRight _ _ _ qq332 _ (HeckeWeil.Money.payRight _ _ _ qq311 _ qq337)
     have qq340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log s)) _ (@HeckeWeil.Money.payLeft 40960000 qq94 _ qq228 qq53 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq53))
     let qq341 := qq102 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) + (HeckeWeil.Money.scale 675840000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 143360000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq342 := HeckeWeil.Money.payLeft _ _ _ qq341 _ (HeckeWeil.Money.payLeft _ _ _ qq310 _ qq340)
     have qq345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 143360000 _ qq89 qq90 qq88 (@HeckeWeil.Money.payLeaf 0 143360000 qq88))
     have qq346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq345
     let qq347 := qq95 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq97)) + qq341
     have qq348 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (HeckeWeil.Money.payLeft _ _ _ qq281 _ qq346)
     have qq350 := HeckeWeil.Money.payLeaf 286720000 143360000 (Real.log 1)
     have qq351 := HeckeWeil.Money.payLeft _ _ _ (qq89 + qq90) _ qq350
     have qq352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq351
     have qq353 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (HeckeWeil.Money.payLeft _ _ _ qq281 _ qq352)
     have qq354 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq354
     have qq356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1) _ qq355
     have qq357 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq356)
     let qq358 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467585000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq91 + qq281
     have qq359 := HeckeWeil.Money.payScale 143360000 2 (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1 + (HeckeWeil.Money.scale 143360000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467298280000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq91 + qq281 + qq347) (qq358 + qq347) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq357)
     have qq360 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq359 (@HeckeWeil.Money.payRight 143360000 qq347 _ qq358 _ (@HeckeWeil.Money.payLeft 143360000 _ qq100 qq341 _ (@HeckeWeil.Money.payRight 143360000 _ qq99 qq95 _ qq292)))
     have qq362 := HeckeWeil.Money.payLeaf 409600000 266240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq363 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq362
     have qq364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ qq363
     have qq365 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq102 _ qq364)
     let qq366 := qq358 + qq103
     have qq367 := HeckeWeil.Money.payScale 65000 4096 qq366 (qq358 + (qq100 + qq341)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq358 _ qq365)
     have qq368 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985467585000000 1236430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq368
     have qq370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989926788260972 1) _ qq369
     have qq371 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq370)
     have qq372 := HeckeWeil.Money.payScale 65000 19022 qq366 (qq92 + qq281 + qq103) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq371)
     have qq378 := fun (qq33 : qq36 = qq37 → qq39 = qq40 → 0 < qq35 → qq34 ≤ qq39 → 0 < qq40) (qq41 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq42 : qq40 ≤ qq34) (qq43 : qq46 = qq47 + Real.log s) (qq48 : 0 < qq44) (qq49 : qq53 < qq54) (qq55 : qq53 = qq56 + qq46) (qq57 : qq34 ≤ qq39) (qq58 : qq54 = Real.log
       (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + Real.log s) (qq59 : qq39 = qq40) (qq60 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq61) (qq62 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq63 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq64 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq65 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq66 : Real.log
       (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq67 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 1
       (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)) (qq68 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq69 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq70 : Real.log 1 = 0) (qq71 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq72 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq73 : qq47 = HeckeWeil.Money.scale 4 qq74) (qq75 : qq56 = HeckeWeil.Money.scale 2 qq76) (qq77 : qq76 = -qq78) (qq79 : qq36 = qq37) => have qq108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq104
       (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq107) (@HeckeWeil.Money.flipEq qq76 _ qq77) :); have qq113 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 40960000 2 _ _ qq76
       (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq107)) qq112 (@HeckeWeil.Money.flipEq qq56 _ qq75) :); have qq125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq122 qq124 (@HeckeWeil.Money.flipEq qq47 _ qq73) :);
       have qq126 := (HeckeWeil.Money.stepLL _ _ _ qq108 (HeckeWeil.Money.stepLL _ _ _ qq113 qq125) :); have qq141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq135 qq140 (@HeckeWeil.Money.flipEq _ _ qq72) :);
       have qq146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq139) qq145 (@HeckeWeil.Money.flipEq _ _ qq71) :); have qq152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 204800000 _) qq151
       (HeckeWeil.Money.flipEq _ _ qq70) :); have qq153 := (HeckeWeil.Money.stepLL _ _ _ qq141 (HeckeWeil.Money.stepLL _ _ _ qq146 qq152) :); have qq171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq154)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq166 qq170) (@HeckeWeil.Money.weakenEq _ _ qq67) :); have qq180 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq176 qq179)
       (@HeckeWeil.Money.weakenEq _ _ qq66) :); have qq191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 qq163 qq164 _ _ (HeckeWeil.Money.payRight _ _ _ qq161 _ qq159))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq187 qq190) (@HeckeWeil.Money.weakenEq _ _ qq65) :); have qq192 := (HeckeWeil.Money.stepLL _ _ _ qq171 (HeckeWeil.Money.stepLL _ _ _ qq180 qq191) :);
       have qq207 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq205 (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq206) (@HeckeWeil.Money.flipEq _ _ qq64) :); have qq224 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq217 qq220) (HeckeWeil.Money.payRight _ _ _ qq216 _ qq223) (@HeckeWeil.Money.flipEq _ _ qq63) :); have qq236 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq216 _ qq227) qq235 (@HeckeWeil.Money.weakenEq qq54 _ qq58) :); have qq237 := (HeckeWeil.Money.stepLL _ _ _ qq207 (HeckeWeil.Money.stepLL _ _ _ qq224 qq236) :);
       have qq238 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq126 qq153) (HeckeWeil.Money.stepLL _ _ _ qq192 qq237) :); have qq248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq244
       (HeckeWeil.Money.payRight _ _ _ qq247 _ qq246) (@HeckeWeil.Money.flipEq qq53 _ qq55) :); have qq258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq254 qq255) qq257
       (@HeckeWeil.Money.flipEq qq46 _ qq43) :); have qq321 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq314 qq320 qq69 :); have qq334 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq328 qq333 qq68 :);
       have qq339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq335 qq338 qq60 :); have qq343 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq332 _ qq342) (@HeckeWeil.Money.payRight 40960000 _ _ qq332 qq54
       (@HeckeWeil.Money.payLeft 40960000 _ _ qq341 qq54 (@HeckeWeil.Money.payLeft 40960000 _ qq95 qq310 qq54 qq225))) qq49 :); have qq344 := (HeckeWeil.Money.stepTT _ _ _ qq334 (HeckeWeil.Money.stepLT _ _ _ qq339 qq343) :);
       have qq361 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq353 qq360 qq41 :); have qq373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq367 qq372 qq62 :); have qq377 := (fun (qq80 : 0 ≤ qq35) =>
       have qq269 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq263 qq268 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ qq35 0 3 qq80)) :); have qq270 := (HeckeWeil.Money.stepLL _ _ _ qq248 (HeckeWeil.Money.stepLL _ _ _ qq258 qq269) :);
       have qq289 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq288 qq48 qq80) :); have qq290 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq277 qq282 (HeckeWeil.Money.flipEq _ _ qq289) :); have qq304 := (qq33 qq79 qq59
       (HeckeWeil.Money.protectCut _ qq288 qq48 qq80) qq57 :); have qq305 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq304) :); have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq300
       (HeckeWeil.Money.payRight _ _ _ qq296 _ qq303) qq305 :); have qq322 := (HeckeWeil.Money.stepLT _ _ _ qq290 (HeckeWeil.Money.stepLT _ _ _ qq306 qq321) :); have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 143360000 _ _ qq332 qq96 (@HeckeWeil.Money.payLeft 143360000 _ _ qq341 qq96 (@HeckeWeil.Money.payRight 143360000 _ qq310 qq95 qq96 qq302))) qq348 (@HeckeWeil.Money.Bridge.cmpLe _ qq40 qq96
       (@HeckeWeil.Money.Bridge.right qq40) _ qq34 qq88 (@HeckeWeil.Money.Bridge.right qq34) qq304 qq42) :); have qq374 := (HeckeWeil.Money.stepLL _ _ _ qq349 (HeckeWeil.Money.stepLL _ _ _ qq361 qq373) :);
       have qq375 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq270 qq322) (HeckeWeil.Money.stepTL _ _ _ qq344 qq374) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq238 qq375) :) :);
       (HeckeWeil.Money.refuteLe _ _ qq377 :)
     let qq384 := HeckeWeil.Money.scale 0 qq35
     let qq385 := HeckeWeil.Money.scale 100 qq40 + HeckeWeil.Money.scale 100 qq39
     let qq386 := qq37 + qq384 + qq385
     have qq387 := HeckeWeil.Money.payScale 1 1 qq386 (qq37 + qq36 + qq385) qq35 (@HeckeWeil.Money.payLeft 1 _ _ _ qq35 (@HeckeWeil.Money.payRight 1 _ qq36 qq37 qq35 (@HeckeWeil.Money.payLeaf 0 1 qq35)))
     have qq388 := HeckeWeil.Money.payScale 1 100 qq386 (HeckeWeil.Money.scale 200 qq34 + qq384 + qq385) qq34 (@HeckeWeil.Money.payLeft 100 _ _ qq385 qq34 (@HeckeWeil.Money.payLeft 100 qq37 _ qq384 qq34
       (@HeckeWeil.Money.payLeaf 100 100 qq34)))
     have qq390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq40) _ (HeckeWeil.Money.payLeaf 0 100 qq39)
     have qq391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq34 + qq384) _ qq390
     have qq392 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq39) _ (HeckeWeil.Money.payLeaf 100 100 qq40)
     have qq393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq34 + qq384) _ qq392
     have qq395 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq34 + qq384 + (HeckeWeil.Money.scale 200 qq40 + HeckeWeil.Money.scale 0 qq39))
     have qq396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq34) _ (HeckeWeil.Money.payLeaf 0 1 qq35)
     have qq397 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq40 + HeckeWeil.Money.scale 0 qq39) _ qq396
     have qq403 := fun (qq379 : qq36 = qq37) (qq380 : qq39 = qq40) (qq381 : 0 < qq35) (qq382 : qq34 ≤ qq39) => have qq389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq387 qq388 (HeckeWeil.Money.weakenEq _ _ qq379) :);
       have qq394 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq391 qq393 (HeckeWeil.Money.weakenEq _ _ qq380) :); have qq398 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq395 qq397 qq381 :); have qq399 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 _ _ _ qq34 (@HeckeWeil.Money.payLeft 100 qq37 _ qq36 qq34 (@HeckeWeil.Money.payLeaf 100 100 qq34))) (@HeckeWeil.Money.payRight 100 _ qq385 _ qq39 qq390) qq382 :); have qq402 := (fun (qq383 : qq40 ≤ 0) =>
       have qq400 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq40 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq40 qq392) (@HeckeWeil.Money.payZero 100 _) qq383) qq399 :); have qq401 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq389 qq394) (HeckeWeil.Money.stepTL _ _ _ qq398 qq400) :); (HeckeWeil.Money.crash _ qq401 :) :); (HeckeWeil.Money.refuteLe _ _ qq402 :)
     have qq404 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq414 := fun (qq405 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq406 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq408 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq405 :);
       have qq409 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq406 :); have qq413 := (fun (qq407 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq411 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq410 qq407 :);
       have qq412 := (HeckeWeil.Money.stepTT _ _ _ qq408 (HeckeWeil.Money.stepTT _ _ _ qq409 qq411) :); (HeckeWeil.Money.crash _ qq412 :) :); (HeckeWeil.Money.refuteLt _ _ qq413 :)
     have qq415 := HeckeWeil.Money.protectCut _ qq414 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq416 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq404 2) HeckeWeil.Money.DB.onePos qq415
     have qq420 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq39) _ (HeckeWeil.Money.payLeaf 0 1 qq40)
     have qq421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq34) _ qq420
     have qq422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq40) _ (HeckeWeil.Money.payLeaf 1 1 qq39)
     have qq423 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq34) _ qq422
     have qq428 := fun (qq417 : qq39 = qq40) (qq418 : qq39 ≤ qq34) => have qq424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq421 qq423 (HeckeWeil.Money.flipEq _ _ qq417) :); have qq427 := (fun (qq419 : qq34 < qq40) =>
       have qq425 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq39 qq34 qq423 (@HeckeWeil.Money.payLeft 1 _ _ _ qq34 (@HeckeWeil.Money.payLeaf 1 1 qq34)) qq418) (@HeckeWeil.Money.payLt 0 _ _ _ qq34 qq40
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq34 (@HeckeWeil.Money.payLeaf 1 1 qq34)) qq421 qq419) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq424 qq425) :) :); (HeckeWeil.Money.refuteLt _ _ qq427 :)
     have qq429 := HeckeWeil.Money.NormLemma.ticomm qq38 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq430 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq431 := HeckeWeil.Money.DB.rpPos _ qq38 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq432 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have qq433 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq38 qq38
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq38)))
     have qq434 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq432 qq433
     have qq435 := HeckeWeil.Money.Translate.yes _ _ qq434 (Param.r_eq u.base)
     have qq436 := HeckeWeil.Money.DB.logPosLe _ _ qq431 (HeckeWeil.Money.flipEq _ _ qq435)
     have qq437 := HeckeWeil.Money.protectCut _ qq428 (HeckeWeil.Money.DB.rpLog _ _ _ qq429 qq430) qq436
     have qq444 := fun (qq440 : qq35 ≤ 0) => have qq443 := (fun (qq441 : 0 < qq34) => have qq442 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq34) qq441 :); (HeckeWeil.Money.absurdLt _ _ qq442 qq440 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq443 :)
     have qq447 := fun (qq438 : 0 < qq34) => have qq446 := (fun (qq439 : qq35 ≤ 0) => HeckeWeil.Money.badPair _ _ qq438 (HeckeWeil.Money.protectCut _ qq444 qq439) :); (HeckeWeil.Money.refuteLe _ _ qq446 :)
     have qq448 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq449 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq450 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq449
     have qq451 := HeckeWeil.Money.NormLemma.tr _ _ _ qq450 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq452 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq451
     have qq453 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq452) (HeckeWeil.Money.NormLemma.rr qq38)
     have qq454 := HeckeWeil.Money.Translate.yes _ _ qq453 (Param.t_big u.base)
     have qq455 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq454
     have qq456 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq404 2) HeckeWeil.Money.DB.onePos qq415) qq455
     have qq457 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq40) _ _ _ (HeckeWeil.Money.Bridge.right qq34) qq456 qq437
     have qq458 := HeckeWeil.Money.DB.evenPos _ 4 (HeckeWeil.Money.protectCut _ qq447 qq457)
     have qq459 := HeckeWeil.Money.DB.mulPP _ _ qq458 (@WorkshopV.pos u D s W)
     have qq460 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 3) (HeckeWeil.Money.protectCut _ qq447 qq457)
     have qq461 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq50) qq460
     have qq462 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 qq461) qq459
     have qq463 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have qq464 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have qq465 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have qq466 := HeckeWeil.Money.NormLemma.tr _ _ _ qq463 (HeckeWeil.Money.NormLemma.tr _ _ _ qq464 qq465)
     have qq467 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq466
     have qq468 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq467
     have qq469 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have qq470 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq468 qq469)
     have qq471 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq470 qq470
     have qq472 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 99999999999999999999 0 199999999999999999999 0 rfl
     have qq473 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq471 qq472) (HeckeWeil.Money.NormLemma.rr s)
     have qq474 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq35 (@HeckeWeil.Money.NormLemma.co₂ _ qq34 qq34 _ _ (@HeckeWeil.Money.NormLemma.rr qq34) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq34 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
     have qq475 := HeckeWeil.Money.NormLemma.tr _ _ _ qq474 (HeckeWeil.Money.NormLemma.rpnat qq35 3)
     have qq476 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (qq34 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) qq475
     have qq477 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) qq476
     have qq478 := HeckeWeil.Money.NormLemma.tr _ _ _ qq477 (HeckeWeil.Money.NormLemma.ticomm s qq44)
     have qq479 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 4))
     have qq480 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
     have qq481 := HeckeWeil.Money.NormLemma.tr _ _ _ qq480 (HeckeWeil.Money.NormLemma.qp_inv 3 0)
     have qq482 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq481
     have qq483 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 3)
     have qq484 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 4) (HeckeWeil.Money.NormLemma.tr _ _ _ qq482 qq483)
     have qq485 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq35 (@HeckeWeil.Money.NormLemma.co₂ _ qq34 qq34 _ _ (@HeckeWeil.Money.NormLemma.rr qq34) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq34 _)) qq484
     have qq486 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq485)
     have qq487 := HeckeWeil.Money.NormLemma.tr _ _ _ qq486 (HeckeWeil.Money.NormLemma.ti1' qq51)
     have qq488 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq34 * 100) (1 / 4)))) _ qq479 qq487
     have qq489 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq488 (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq490 := HeckeWeil.Money.NormLemma.tr _ _ _ qq489 (HeckeWeil.Money.NormLemma.rpnat qq51 1)
     have qq491 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 4))) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (mistV u) 2) qq490
     have qq492 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq478 qq491
     have qq493 := HeckeWeil.Money.NormLemma.tr _ _ _ qq492 (HeckeWeil.Money.NormLemma.ticomm qq45 qq52)
     have qq494 := HeckeWeil.Money.Translate.r_le ((C0 + C0) * s) qq5 _ _ qq473 qq493
     have qq496 := HeckeWeil.Money.stepTL _ _ _ qq431 (HeckeWeil.Money.flipEq _ _ qq435)
     have qq497 := HeckeWeil.Money.DB.logPosLe _ _ qq496 (HeckeWeil.Money.weakenEq _ _ qq435)
     have qq498 := HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 s
     have qq499 := HeckeWeil.Money.DB.Same.pos qq498 (@WorkshopV.pos u D s W)
     have qq500 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have qq501 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
     have qq502 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
     have qq503 := HeckeWeil.Money.LogConst.splitLog 199999999999999999999 95367431640624 1 2097151 rfl
     have qq504 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq506 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq447 qq457)
     have qq507 := fun (qq32 : ¬(C0 + C0) * s ≤ qq5) => have qq495 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq494 qq32) :); have qq505 := (HeckeWeil.Money.protectCut _ qq378
       (HeckeWeil.Money.protectCut _ qq403) qq416 qq437 (HeckeWeil.Money.DB.mulLogP _ _ qq459) qq458 (HeckeWeil.Money.DB.logPosLt _ _ qq462 qq495) (HeckeWeil.Money.DB.mulLogP _ _ qq462) qq497 (HeckeWeil.Money.DB.mulLogP _ _ qq499)
       (HeckeWeil.Money.DB.rpLog _ _ _ qq429 qq430) (@HeckeWeil.Money.DB.logPosLe _ qq38 (@Real.exp_pos _) qq454) qq500 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
       (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) qq501 qq502 qq503 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq504 (HeckeWeil.Money.DB.powLog qq35 4)
       (HeckeWeil.Money.DB.powLog qq51 2) (Real.log_inv qq50) (HeckeWeil.Money.DB.mulScale 99 0 qq34) :); (HeckeWeil.Money.badPair _ _ qq505 qq506 :)
     have qq508 := Eq.mpr (_root_.id qq31) (Classical.byContradiction qq507)
     have qq509 := Eq.mpr (_root_.id qq28) (Eq.mpr (_root_.id qq29) qq508)
     have qq510 := Eq.mpr (_root_.id qq26) (Eq.mpr (_root_.id qq27) qq509)
     have qq511 := LE.le.trans (@Finset.sum_le_sum _ _ _ _ _ _ _ qq18 qq24) qq510
     have qq512 := Eq.mpr qq11 (Eq.mpr (_root_.id (congrFun' qq17 qq5)) qq511)
     have qq513 := Eq.mpr (_root_.id qq7) (Eq.mpr (_root_.id qq9) qq512)
     exact Eq.mpr qq6 qq513)

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
