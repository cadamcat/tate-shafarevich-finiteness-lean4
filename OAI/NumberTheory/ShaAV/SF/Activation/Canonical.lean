-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Compile
import OAI.NumberTheory.ShaAV.SF.Activation.Launch
import OAI.NumberTheory.ShaAV.SF.Activation.Exhibit
public import OAI.NumberTheory.ShaAV.SF.Activation.Voucher

/- Modified from ShaFiniteness.Activation.Canonical; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open MeasureTheory

variable (v : VoucherV d c.q)

private abbrev ask (t) := (v.plan.ramp t).probe v.plan.ok

private def shrunk : c.P.toBoard.Bases := c.S.shrink c.slot (ask c v 0)

open Classical in
private lemma harness : HarnessV c.P v.w.gauge (shrunk c v) where
  ok := v.w.gauge.ok
  fin := c.S.shrink_fin ..
  le m := c.S.shrink_le _ _ m
  ram m := c.S.ram_le_shrink _ _ m
  extra _ i hi _ hx :=
    ((c.S.mem_shrink _ (ask c v 0)).mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

local notation "receipt" => c.critical.receipt (shrunk c v) (HarnessV.fin (harness c v))
local notation "G" => v.w.gauge.G 0

private lemma ramp_web (t) :
    cut (c.ramp v.w v.N) t =
      c.S.web c.slot (ask c v t).block (ask c v t).thinner := by
  rw [ramp, offset, ← (c.fits_depth v.w v.N).add_eq_cadd, Blocks.cut_add, Blocks.glue]
  refine iSup_congr fun i => ?_
  rw [c.rack_inf v.w v.N (c.fresh_depth v.N v.w _), c.cut_depth]
  rfl

private lemma uses_ticket :
    tally receipt (warp (c.P.act G) (c.ramp v.w v.N)) (-(4*C0)) (2*C0) =
      v.plan.ticket c.S.fee := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [cut_warp (v.w.gauge.ok.bijective _), ramp_web]
  exact (c.S.fee_extra (s := c.slot) (p := ask c v t)
    ((v.plan.valid t).mono c.menu)).symm

variable {c} [PriceTheory] {J : ArchKitV d.arena} {Y Z : c.Flag}

set_option maxHeartbeats 4000000 in
private lemma input (h : c.Primer v.w J v.N Y Z) :
    tally receipt (warp (c.P.act G) (c.load v.w v.N Z)) (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee := by
  have rg := (v.w.gauge.ok.Ggood 0).rat
  have s := (h.masked_load.push_act rg).stock
  have le := (harness c v).le
  calc
    _ ≤ tally receipt (warp (c.P.act G) (c.load v.w v.N Z)) (C0 + -(4*C0)) (C0 + 2*C0) :=
      tally_sub_le s.simple (fun t => c.funded.receipt_nonneg le (s.mem t))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ tally c.critical.balance Z (-C0) C0 + _ := by
      rw [h.load_ramp, warp_cadd, c.gauge_fix v.w v.w.gauge.ok h.fresh]
      exact c.funded.tally_receipt le h.masked.stock
        ((c.masked_ramp ..).push_act rg).stock h.cap
        (((c.cap_ramp ..).warp _).2.trans (anchor_mono (by (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := Real.log (Nat.cast (Param.r u.base))
                                                            let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                            let q5 := q4⁻¹
                                                            let q6 := Real.log q5
                                                            have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 q6)
                                                            let q8 := Real.log q3
                                                            let q9 := HeckeWeil.Money.scale 40960000 q8
                                                            let q10 := Real.log q4
                                                            let q11 := HeckeWeil.Money.scale 40960000 q10
                                                            let q12 := q9 + q11
                                                            have q13 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q12 _ q7)
                                                            let q14 : ℝ := Nat.cast u.base.t
                                                            let q15 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q14
                                                            let q16 := Real.log q15
                                                            let q17 := HeckeWeil.Money.scale 40960000 q16
                                                            let q18 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q17
                                                            let q19 := Real.log q14
                                                            let q20 := HeckeWeil.Money.scale 40960000 q19 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                            let q21 := q18 + q20 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            let q22 := HeckeWeil.Money.scale 0 q6
                                                            let q23 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q22
                                                            have q24 := HeckeWeil.Money.payLeft _ _ _ q23 _ (@HeckeWeil.Money.payRight 40960000 _ q11 q9 q10 (@HeckeWeil.Money.payLeaf 0 40960000 q10))
                                                            have q25 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q24
                                                            have q26 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q25)
                                                            have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q13) q26 (@HeckeWeil.Money.weakenEq q6 _ (@Real.log_inv q4))
                                                            have q28 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                            have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q28
                                                            have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q29
                                                            let q31 := HeckeWeil.Money.scale 0 q10
                                                            let q32 := q9 + q31
                                                            let q33 := q32 + q23
                                                            have q34 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q30)
                                                            let q35 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33
                                                            let q36 := q35 + q21
                                                            have q37 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q36
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33 + q21) 1 q34
                                                            have q38 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                            have q39 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1) _ q38
                                                            have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q39
                                                            have q41 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q40)
                                                            have q42 := HeckeWeil.Money.payScale 40960000 1 q36
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 81920000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q33 + q21)
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q41
                                                            have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q42 (@HeckeWeil.Money.flipEq _ _
                                                              (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                            have q44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 40960000 q20 _ q18 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                            have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 (HeckeWeil.Money.payRight _ _ _ q35 _ q44) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                            have q46 := HeckeWeil.Money.payLeaf 122880000 122880000 (Real.log 1)
                                                            have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q46
                                                            have q48 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q47
                                                            let q49 := q18 + (HeckeWeil.Money.scale 40960000 q19 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                            have q50 := HeckeWeil.Money.payLeft _ _ _ (q49 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q48)
                                                            have q51 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 122880000 _) q50 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                            have q52 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q27 q43) (HeckeWeil.Money.stepLL _ _ _ q45 q51)
                                                            have q53 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000 860160000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 245760000 (Real.log 1)) _ q53
                                                            have q55 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q54
                                                            let q56 := q49 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q57 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q55)
                                                            let q58 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q33
                                                            let q59 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 245760000 (Real.log 1)) + q33
                                                            have q60 := HeckeWeil.Money.payScale 40960000 21 (q58 + q56) (q59 + q56) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q57
                                                            have q61 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                            have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q61
                                                            have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))) _ q62
                                                            have q64 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q63)
                                                            have q65 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
                                                            have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q65
                                                            have q67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))) _ q66
                                                            have q68 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q67)
                                                            have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q60 q64) q68 (@HeckeWeil.Money.flipEq _ _
                                                              (@HeckeWeil.Money.LogConst.splitLog 199999999999999999999 1 21 95367431640624 rfl))
                                                            have q70 := HeckeWeil.Money.payLeaf 40960000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                            have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q70
                                                            have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q71
                                                            let q73 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1)) + q33
                                                            have q74 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q72)
                                                            let q75 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q76 := HeckeWeil.Money.payScale 40960000 10 (q73 + (q49 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (q73 + q75) (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 24 0)) q74
                                                            have q77 := HeckeWeil.Money.payLeaf 204800000 40960000 (Real.log 1)
                                                            have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q77
                                                            have q79 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q78
                                                            have q80 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q79)
                                                            have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q61
                                                            have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))) _ q81
                                                            have q83 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q82)
                                                            have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q76 q80) q83 (@HeckeWeil.Money.flipEq _ _
                                                              (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
                                                            have q85 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                            have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q85
                                                            have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q86
                                                            have q88 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q87)
                                                            let q89 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q90 := HeckeWeil.Money.payScale 40960000 1 (q73 + q89) (q73 + (q49 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q88
                                                            have q91 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                            have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q91
                                                            have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q92
                                                            have q94 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q93)
                                                            have q95 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 204800000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 40960000 q23 _ q32 _
                                                              (@HeckeWeil.Money.payLeft 40960000 _ _ q22 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                            have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q90 q94) (HeckeWeil.Money.payLeft _ _ _ q89 _ q95) (@HeckeWeil.Money.flipEq _ _
                                                              (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                            have q97 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000 81920000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q97
                                                            have q99 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
                                                            let q100 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q22
                                                            let q101 := q32 + q100
                                                            have q102 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q99)
                                                            let q103 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q101
                                                            have q104 := HeckeWeil.Money.payScale 40960000 2 (q103 + q89)
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q101 + q89) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q102
                                                            have q105 := HeckeWeil.Money.payLeaf 163840000 40960000 (Real.log 1)
                                                            have q106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465743800000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q105
                                                            have q107 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q106
                                                            have q108 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q107)
                                                            have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q91
                                                            have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q109
                                                            have q111 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q110)
                                                            have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q108) q111 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                            have q113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q69 q84) (HeckeWeil.Money.stepLL _ _ _ q96 q112)
                                                            have q114 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                            let q115 := HeckeWeil.Money.scale 0 q8
                                                            have q116 := HeckeWeil.Money.payRight _ _ _ (q115 + q31) _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q114)
                                                            have q117 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ q116
                                                            let q118 := q49 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q119 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payLeaf 0 40960000 q8)
                                                            have q120 := HeckeWeil.Money.payLeft 40960000 (q115 + q31) q32 q100 q8 q119
                                                            have q121 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ q120
                                                            have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q117) (HeckeWeil.Money.payLeft _ _ _ q118 _ q121)
                                                            have q123 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payLeaf 0 40960000 q10)
                                                            let q124 := q115 + q11
                                                            have q125 := HeckeWeil.Money.payLeft 40960000 (q115 + q31) q124 q23 q10 q123
                                                            have q126 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ q125
                                                            have q131 := fun (q127 : 0 < q5) => have q130 := (fun (q128 : q4 ≤ 0) => have q129 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q4) q128 :);
                                                              (HeckeWeil.Money.absurdLe _ _ q129 q127 :) :); (HeckeWeil.Money.refuteLe _ _ q130 :)
                                                            have q132 := HeckeWeil.Money.NormLemma.qp_pos 199999999999999999999 0
                                                            have q133 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                              (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _))
                                                            have q134 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q133
                                                            have q135 := HeckeWeil.Money.NormLemma.tr _ _ _ q134 (HeckeWeil.Money.NormLemma.ti1' q5)
                                                            have q136 := HeckeWeil.Money.NormLemma.tr _ (1 * (q3 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q135
                                                            have q137 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                            have q138 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                            have q139 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                            have q140 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                            have q141 := HeckeWeil.Money.NormLemma.tr _ _ _ q138 (HeckeWeil.Money.NormLemma.tr _ _ _ q139 q140)
                                                            have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q141
                                                            have q143 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q142
                                                            have q144 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                            have q145 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q143 q144)
                                                            have q146 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q145
                                                            have q147 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                            have q148 := HeckeWeil.Money.Translate.r_le _ (2 * C0) _ _ q136 (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q147)
                                                            have q153 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            let q154 := HeckeWeil.Money.scale 0 q19 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                            have q155 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q153)
                                                            have q156 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q155
                                                            let q157 := q124 + q23
                                                            let q158 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157
                                                            have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                              (HeckeWeil.Money.payLeaf 0 40960000 q19)
                                                            have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q18 _ q159)
                                                            have q161 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q158 _ q156) (HeckeWeil.Money.payRight _ _ _ q158 _ q160)
                                                            have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q16)
                                                            have q163 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q162)
                                                            let q165 := HeckeWeil.Money.scale 1 q4
                                                            let q166 := HeckeWeil.Money.scale 100 q3
                                                            let q168 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q14)
                                                            let q172 := HeckeWeil.Money.scale 0 q4
                                                            let q173 := HeckeWeil.Money.scale 100 q15
                                                            let q174 := q173 + HeckeWeil.Money.scale 100 q168
                                                            let q175 := q166 + q172 + q174
                                                            have q176 := HeckeWeil.Money.payScale 1 1 q175 (q166 + q165 + q174) q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payRight 1 _ q165 q166 q4
                                                              (@HeckeWeil.Money.payLeaf 0 1 q4)))
                                                            let q177 := HeckeWeil.Money.scale 200 q3 + q172
                                                            have q178 := HeckeWeil.Money.payScale 1 100 q175 (q177 + q174) q3 (@HeckeWeil.Money.payLeft 100 _ _ q174 q3 (@HeckeWeil.Money.payLeft 100 q166 _ q172 q3
                                                              (@HeckeWeil.Money.payLeaf 100 100 q3)))
                                                            have q180 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payLeaf 0 100 q168)
                                                            let q181 := HeckeWeil.Money.scale 0 q168
                                                            have q182 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeaf 100 100 q15)
                                                            let q184 := HeckeWeil.Money.scale 200 q15 + q181
                                                            have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q4)
                                                            have q191 := fun (q164 : q165 = q166) (q167 : q168 = q15) (q169 : 0 < q4) (q170 : q3 ≤ q168) => have q179 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q176 q178
                                                              (HeckeWeil.Money.weakenEq _ _ q164) :); have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q177 _ q180) (HeckeWeil.Money.payRight _ _ _ q177 _ q182)
                                                              (HeckeWeil.Money.weakenEq _ _ q167) :); have q186 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q177 + q184))
                                                              (HeckeWeil.Money.payLeft _ _ _ q184 _ q185) q169 :); have q187 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q3
                                                              (@HeckeWeil.Money.payLeft 100 q166 _ q165 q3 (@HeckeWeil.Money.payLeaf 100 100 q3))) (@HeckeWeil.Money.payRight 100 _ q174 _ q168 q180) q170 :); have q190 := (fun
                                                              (q171 : q15 ≤ 0) => have q188 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q15 _ (@HeckeWeil.Money.payRight 100 _ q184 _ q15 q182)
                                                              (@HeckeWeil.Money.payZero 100 _) q171) q187 :); have q189 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q179 q183) (HeckeWeil.Money.stepTL _ _ _ q186 q188) :);
                                                              (HeckeWeil.Money.crash _ q189 :) :); (HeckeWeil.Money.refuteLe _ _ q190 :)
                                                            have q192 := HeckeWeil.Money.NormLemma.ticomm q14 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q193 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                            have q194 := HeckeWeil.Money.DB.rpPos _ q14 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                            have q195 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                            have q196 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                              (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q14 q14 (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q14)))
                                                            have q197 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q195 q196) (Param.r_eq u.base)
                                                            have q198 := HeckeWeil.Money.stepTL _ _ _ q194 (HeckeWeil.Money.flipEq _ _ q197)
                                                            have q199 := HeckeWeil.Money.DB.logPosLe _ _ q198 (HeckeWeil.Money.weakenEq _ _ q197)
                                                            have q203 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1
                                                            have q204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q203
                                                            have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q204
                                                            let q206 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q16
                                                            let q207 := q206 + q154
                                                            let q208 := q207 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q209 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q205)
                                                            let q210 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157 + q208
                                                            have q211 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002046652204 6931 q210 (q158 + q208) 1 q209
                                                            have q212 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020465661880000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q212
                                                            have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q213
                                                            have q215 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q214)
                                                            let q216 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040932183920000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157 + q208
                                                            have q217 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002046652204 10000 q210 q216 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0)) q215
                                                            have q218 := HeckeWeil.Money.payLt _ _ _ _ _ _ q211 q217 HeckeWeil.Money.LogConst.lower
                                                            have q219 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020468614350000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020463569570000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q219
                                                            have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q220
                                                            have q222 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q221)
                                                            let q223 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020468614350000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157 + q208
                                                            have q224 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002046356957 10000 q223 q216 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0)) q222
                                                            have q225 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1
                                                            have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
                                                            have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020468614350000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q226
                                                            have q228 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q227)
                                                            let q229 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020468614350000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157 + q208
                                                            have q230 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002046356957 6932 q223 q229 1 q228
                                                            have q231 := HeckeWeil.Money.payLt _ _ _ _ _ _ q224 q230 HeckeWeil.Money.LogConst.upper
                                                            have q233 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000 2092310000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ q233
                                                            have q235 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q234
                                                            have q236 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q235)
                                                            let q237 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q157
                                                            let q238 := q237 + q208
                                                            have q239 := HeckeWeil.Money.payScale 110000 19021 q238 q229 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q236
                                                            have q240 := HeckeWeil.Money.payLeaf 0 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                            have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q240
                                                            have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q241
                                                            have q243 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q207 _ q242)
                                                            have q244 := HeckeWeil.Money.payScale 110000 4096 q238 (q237 + (q207 + (HeckeWeil.Money.scale 81920000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q243
                                                            have q245 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                            have q246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q65
                                                            have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))) _ q246
                                                            have q248 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q207 _ q247)
                                                            have q251 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                            have q252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19) _ q251
                                                            have q253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q206 _ q252)
                                                            let q254 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 40960000 q6
                                                            let q255 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + (q124 + q254)
                                                            have q256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
                                                              (HeckeWeil.Money.payLeaf 0 40960000 q19)
                                                            have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q206 _ q256)
                                                            have q258 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                              (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                              (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                            have q259 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q258
                                                            have q260 := HeckeWeil.Money.NormLemma.tr _ _ _ q259 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                            have q261 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q260
                                                            have q262 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q261) (HeckeWeil.Money.NormLemma.rr q14)
                                                            have q263 := HeckeWeil.Money.Translate.yes _ _ q262 (Param.t_big u.base)
                                                            have q264 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q263
                                                            have q265 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q255 _ q253) (HeckeWeil.Money.payRight _ _ _ q255 _ q257) q264
                                                            have q266 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 40960000 q8)
                                                            have q267 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q266)
                                                            let q268 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q17 + q20 + (HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                            have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q168) _ (HeckeWeil.Money.payLeaf 0 1 q15)
                                                            have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q272
                                                            have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ (HeckeWeil.Money.payLeaf 1 1 q168)
                                                            have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q274
                                                            have q280 := fun (q269 : q168 = q15) (q270 : q168 ≤ q3) => have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q275 (HeckeWeil.Money.flipEq _ _ q269) :); have q279 := (fun
                                                              (q271 : q3 < q15) => have q277 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q168 q3 q275 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
                                                              (@HeckeWeil.Money.payLeaf 1 1 q3)) q270) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q15 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q273 q271) :);
                                                              (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q276 q277) :) :); (HeckeWeil.Money.refuteLt _ _ q279 :)
                                                            have q281 := HeckeWeil.Money.DB.logPosLe _ _ q194 (HeckeWeil.Money.flipEq _ _ q197)
                                                            have q282 := HeckeWeil.Money.protectCut _ q280 (HeckeWeil.Money.DB.rpLog _ _ _ q192 q193) q281
                                                            have q285 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
                                                            have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q285
                                                            have q287 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q286
                                                            let q288 := q12 + q254
                                                            have q289 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q287)
                                                            have q290 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000 81920000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q290
                                                            have q292 := HeckeWeil.Money.payRight _ _ _
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q291
                                                            have q293 := HeckeWeil.Money.payLeft _ _ _ q268 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q292)
                                                            let q294 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466603960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q288
                                                            have q295 := HeckeWeil.Money.payScale 40960000 2
                                                              (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014185346425924 1 + HeckeWeil.Money.scale 40960000
                                                              (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020466522040000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q288 + q268) (q294 + q268) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q293
                                                            have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000
                                                              (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 40960000 _ q18 q20 _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q153))
                                                            have q297 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q295 (HeckeWeil.Money.payRight _ _ _ q294 _ q296)
                                                            have q298 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                            have q308 := fun (q299 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q300 : HeckeWeil.Money.scale 10000 (Real.log
                                                              (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q302 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                              (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q299 :); have q303 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                              (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 0 30715692 _))) q300 :); have q307 := (fun (q301 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                              have q305 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                              (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q304 q301 :); have q306 := (HeckeWeil.Money.stepTT _ _ _ q302 (HeckeWeil.Money.stepTT _ _ _ q303 q305) :);
                                                              (HeckeWeil.Money.crash _ q306 :) :); (HeckeWeil.Money.refuteLt _ _ q307 :)
                                                            have q309 := HeckeWeil.Money.protectCut _ q308 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                            have q310 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                              (HeckeWeil.Money.Bridge.dyadic _ _ _ q298 2) HeckeWeil.Money.DB.onePos q309
                                                            have q314 := fun (q1 : ¬1 / L u ≤ 2 * C0) => have q149 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q148 q1) :); have q150 := (HeckeWeil.Money.stepLT _ _ _
                                                              (HeckeWeil.Money.relax _ _ q132) q149 :); have q151 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q131 q150) :);
                                                              have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 (HeckeWeil.Money.payLeft _ _ _ q118 _ q126) (HeckeWeil.Money.flipEq _ _ q151) :);
                                                              have q200 := (HeckeWeil.Money.protectCut _ q191 (HeckeWeil.Money.DB.mulScale 99 0 q3) (HeckeWeil.Money.DB.rpLog _ _ _ q192 q193) (HeckeWeil.Money.protectCut _ q131 q150) q199 :);
                                                              have q201 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q200) :); have q202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q161
                                                              (HeckeWeil.Money.payRight _ _ _ q158 _ q163) q201 :); have q232 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q152 q202)
                                                              (HeckeWeil.Money.stepTT _ _ _ q218 q231) :); have q249 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q248 (@HeckeWeil.Money.payLeft 40960000 q237 _ _ q6
                                                              (@HeckeWeil.Money.payRight 40960000 q157 _ _ q6 (@HeckeWeil.Money.payRight 40960000 q23 _ q124 q6 q7))) (HeckeWeil.Money.DB.logPosLt _ _ q132 q149) :);
                                                              have q250 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q239 q244 q245) q249 :); have q283 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                              (HeckeWeil.Money.Bridge.right q15) _ _ _ (HeckeWeil.Money.Bridge.right q3) q200 q282 :); have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                              (@HeckeWeil.Money.payRight 40960000 _ _ q255 q16 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q16 (@HeckeWeil.Money.payLeft 40960000 _ q206 q20 q16 q162)))
                                                              (HeckeWeil.Money.payLeft _ _ _ q268 _ q267) q283 :); have q311 := (HeckeWeil.Money.stepLL _ _ _ q284 (HeckeWeil.Money.payLe _ _ _ _ _ _ q289 q297 q310) :);
                                                              have q312 := (HeckeWeil.Money.stepTL _ _ _ q250 (HeckeWeil.Money.stepLL _ _ _ q265 q311) :); have q313 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q52 q113)
                                                              (HeckeWeil.Money.stepTT _ _ _ q232 q312) :); (HeckeWeil.Money.crash _ q313 :)
                                                            exact Classical.byContradiction q314))))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ _ := add_le_add h.cost (uses_ticket c v).le

variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

private lemma launch_bridge (h : c.Primer v.w J v.N Y Z) (spec : SpecsV v.w J c.l s T) :
    BridgeV c.P s v.w.gauge T (c.load v.w v.N Z) := by
  intro m hot
  obtain ⟨X,p,j,o,r⟩ := spec.ram m.1 hot m.2
  have e := fun σ => (p σ).finalEligible
  exact ⟨X, fun σ => (e σ).rat, fun σ => (j σ).1.integral, c.full.eligible_bijective e, o,
    h.path_load (c.operator spec).rat p, r⟩

private lemma output (h : c.Primer v.w J v.N Y Z) (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance
        (warp (c.P.act G) (cadd (c.printFlag v.N T Z) (c.offset v.w v.N)))
        (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee + scale c.q * u.X ^ 40 := by
  have op := c.operator spec
  rw [← op.unwarp_load v.N]
  have vol : c.P.obj.vol ≤ scale c.q := c.vol.le.trans (by
    rw [actSlot_width]; exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
  refine (launchV c.P c.full vol (harness c v) (launch_bridge v h spec)
    op.bijective op.rat (op.commute (v.w.gauge.ok.Gpure 0) (fun σ => ⟨_,rfl⟩))
    ?_ ((h.masked_load.push_act (v.w.gauge.ok.Ggood 0).rat).stock)).trans
    (add_le_add (input v h) le_rfl)
  refine (c.full.clears op.rat (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2 _
                                    let q2 := scale c.q
                                    let q4 : ℝ := Nat.cast (Param.r u.base)
                                    let q5 := q4 ^ 39
                                    have q10 := fun (q3 : q5 * q2 < 0) (q6 : 0 ≤ q5) => have q9 := (fun (q7 : 0 ≤ q2) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q6 q7) q3 :); (HeckeWeil.Money.refuteLe _ _ q9 :)
                                    have q11 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 39) (@HeckeWeil.Money.NormLemma.tr _ _ q5
                                      (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 38)) (@HeckeWeil.Money.NormLemma.rpnat q4 38))
                                    have q12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q11
                                    have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q12 (HeckeWeil.Money.NormLemma.ticomm q2 q5)
                                    have q14 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q13
                                    have q16 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
                                    have q17 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q4 19) q16
                                    have q19 := fun (q1 : ¬0 ≤ q2 * X u ^ 39) => have q15 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q14 q1) :);
                                      (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q10 q15 q17) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
                                    exact Classical.byContradiction q19)) spec.clears _).mono ?_
  have hc : c.P.capacity = (actSlot c.q).nu := by
    rw [Plate.capacity, c.vol]
    exact (actSlot c.q).rate_mul
  rw [hc, mul_right_comm]
  exact mul_le_of_le_one_left (by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2 _
                                   let q2 := scale c.q
                                   let q4 : ℝ := Nat.cast (Param.r u.base)
                                   let q5 := q4 ^ 39
                                   have q10 := fun (q3 : q5 * q2 < 0) (q6 : 0 ≤ q5) => have q9 := (fun (q7 : 0 ≤ q2) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q6 q7) q3 :); (HeckeWeil.Money.refuteLe _ _ q9 :)
                                   have q11 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 39) (@HeckeWeil.Money.NormLemma.tr _ _ q5
                                     (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 38)) (@HeckeWeil.Money.NormLemma.rpnat q4 38))
                                   have q12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q11
                                   have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q12 (HeckeWeil.Money.NormLemma.ticomm q2 q5)
                                   have q14 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q13
                                   have q16 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
                                   have q17 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q4 19) q16
                                   have q19 := fun (q1 : ¬0 ≤ q2 * X u ^ 39) => have q15 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q14 q1) :);
                                     (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q10 q15 q17) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
                                   exact Classical.byContradiction q19)) (by linarith [(actSlot_nu_bounds c.q).2])

set_option maxHeartbeats 4000000 in
/-- Degree deficit of the printed flag before charging. -/
lemma Primer.canonical (h : c.Primer v.w J v.N Y Z)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance (c.printFlag v.N T Z) (-(2*C0)) (2*C0) ≤
      scale c.q * u.X ^ 41 := by
  have op := c.operator spec
  refine (c.exhibit v.w v.N v.w.gauge.ok v.dvd v.many
    (h.masked_print op.rat).stock (op.fresh h.fresh_work)).trans ?_
  refine (mul_le_mul_of_nonneg_left (output v h spec) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ticket) le_rfl)
    (by norm_num)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
   let q3 := scale c.q
   let q4 := 64 * (q3 * X u + q3 * L u ^ 4 + q3 * X u ^ 40)
   let q5 : ℝ := Nat.cast (Param.r u.base)
   let q6 := Real.log q5
   have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1) _
     (HeckeWeil.Money.payLeaf 0 51250 q6)
   have q8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
   let q9 := q5 ^ 41
   let q10 := Real.log q9
   let q11 := HeckeWeil.Money.scale 1250 q10
   let q12 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log 1) + q11
   let q13 := Real.log (q9 * q3)
   let q14 := HeckeWeil.Money.scale 1250 q13
   let q15 := Real.log q3
   let q16 := Real.log q6
   let q17 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 q16
   let q18 := HeckeWeil.Money.scale 1250 q15 + q17
   let q19 := q14 + q18
   let q20 := q12 + q19
   let q21 := q5 ^ 40
   let q22 := Real.log q21
   let q23 := HeckeWeil.Money.scale 1250 q22
   let q24 := q21 * q3
   let q25 := Real.log q24
   let q26 := HeckeWeil.Money.scale 1250 q25
   let q27 := q5 * q3
   let q28 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
   let q29 := q28 ^ 4
   let q30 := q29 * q3
   let q31 := q27 + q30
   let q32 := q31 + q24
   let q33 := Real.log (HeckeWeil.Money.NormLemma.qp 63 0 * q32)
   let q34 := HeckeWeil.Money.scale 1250 q33
   let q35 := q34 + HeckeWeil.Money.scale 1250 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   let q36 := Real.log q32
   let q37 := HeckeWeil.Money.scale 1250 q36 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q38 : ℝ := Nat.cast u.base.t
   let q39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q38
   let q40 := Real.log q39
   let q41 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 q40
   let q42 := Real.log q38
   let q43 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 q42
   let q44 := q43 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q45 := q41 + q44
   let q46 := q37 + q45
   let q47 := q23 + q26 + q35 + q46
   have q48 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q8)
   let q49 := HeckeWeil.Money.scale 0 q6
   let q50 := HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1 + q49 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q51 := HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1 + HeckeWeil.Money.scale 51250 q6
   let q52 := q51 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q20
   have q53 := HeckeWeil.Money.payScale 1250 41 (q50 + q20 + q47) (q52 + q47) q6 q48
   have q54 := HeckeWeil.Money.payRight _ _ _ q50 _ (@HeckeWeil.Money.payLeft 1250 q12 _ q19 q10 (@HeckeWeil.Money.payRight 1250 q11 _ _ q10 (@HeckeWeil.Money.payLeaf 1250 1250 q10)))
   have q55 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 41)
   have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ q53 (HeckeWeil.Money.payLeft _ _ _ q47 _ q54) q55
   have q57 := HeckeWeil.Money.payLeft _ _ _ q46 _ (@HeckeWeil.Money.payLeft 1250 _ _ q35 q22 (@HeckeWeil.Money.payLeft 1250 _ q23 q26 q22 (@HeckeWeil.Money.payLeaf 0 1250 q22)))
   let q58 := HeckeWeil.Money.scale 2500 q10
   let q59 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log 1) + q58 + q19
   let q60 := q50 + q59
   have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1) _
     (HeckeWeil.Money.payLeaf 0 50000 q6)
   have q62 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q61
   let q63 := HeckeWeil.Money.scale 0 q22 + q26
   let q64 := q63 + q35
   let q65 := q64 + q46
   have q66 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q62)
   let q67 := HeckeWeil.Money.scale 50000 q6
   let q68 := HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1 + q67
   let q69 := q68 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q65
   have q70 := HeckeWeil.Money.payScale 1250 40 (q60 + q65) q69 q6 q66
   have q71 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q5 40)
   have q72 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q60 _ q57) q70 q71
   have q73 := HeckeWeil.Money.payLeaf 29481213564112806128308117551369818420019199999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q73)
   have q75 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q74)
   let q76 := HeckeWeil.Money.scale 29481213564112806128308117551369818420019199999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1 + q67
   let q77 := q76 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q78 := q77 + q59
   let q79 := q78 + q65
   have q80 := HeckeWeil.Money.payScale 425352958651173079329218259289710264320000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q79 q69 1 q75
   have q81 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q81
   have q83 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q82)
   have q84 := HeckeWeil.Money.payScale 425352958651173079329218259289710264320000 1 q79 (q76 + (HeckeWeil.Money.scale 850705917302346158658436518579420528640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q65) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q65 _ q83)
   have q85 := HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q84 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q86 := HeckeWeil.Money.payRight _ _ _ q37 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q44 _ q41 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 _ _ q43 _
     (@HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 _)))
   have q87 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q86)
   have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q83) q87 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q89 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q56 q72) (HeckeWeil.Money.stepLL _ _ _ q85 q88)
   have q90 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264318750 (Real.log 1)
   have q91 := HeckeWeil.Money.payLeft _ _ _ q19 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q90)
   let q92 := q41 + (q43 + HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q93 := q37 + q92
   have q94 := HeckeWeil.Money.payLeft _ _ _ (q64 + q93) _ (HeckeWeil.Money.payRight _ _ _ q77 _ q91)
   have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 425352958651173079329218259289710264318750 _) q94 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q96 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 1250 _ q35 q63 _ (@HeckeWeil.Money.payRight 1250 _ _ q34 _ (@HeckeWeil.Money.payLeaf 0 1250 _)))
   let q97 := HeckeWeil.Money.scale 850705917302346158658436518579420528638750 (Real.log 1) + q58 + q19
   let q98 := q77 + q97
   have q99 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000 7500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q99
   have q101 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q100)
   let q102 := q63 + (q34 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) + q93
   let q103 := q76 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883017500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q104 := HeckeWeil.Money.payScale 1250 6 (q98 + q102) (q103 + q97 + q102) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q102 _ q101)
   have q105 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528638750 1250 (Real.log 1)
   have q106 := HeckeWeil.Money.payLeft _ _ _ q19 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q105)
   have q107 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q106)
   have q108 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q98 _ q96) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q107) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl))
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ (HeckeWeil.Money.payLeaf 0 1250 q33)
   have q110 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q109)
   let q111 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log 1) + q58
   let q112 := q103 + (q111 + q19)
   have q113 := HeckeWeil.Money.payLeaf 0 1250 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   let q114 := HeckeWeil.Money.scale 0 q33
   have q115 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q113)
   have q116 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q115)
   let q117 := q114 + HeckeWeil.Money.scale 1250 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   let q118 := q63 + q117
   have q119 := HeckeWeil.Money.payRight _ _ _ q118 _ (@HeckeWeil.Money.payLeft 1250 q37 _ q92 q36 (@HeckeWeil.Money.payLeft 1250 _ _ _ q36 (@HeckeWeil.Money.payLeaf 1250 1250 q36)))
   have q120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q116 (HeckeWeil.Money.payRight _ _ _ q112 _ q119)
   have q121 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
   have q122 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q5 20) q121
   have q123 := HeckeWeil.Money.DB.mulNN _ _ q122 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q124 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q28 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
   have q125 := HeckeWeil.Money.NormLemma.tr _ _ _ q124 (HeckeWeil.Money.NormLemma.rpnat q28 3)
   have q126 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q6 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) q125
   have q127 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q126
   have q128 := HeckeWeil.Money.NormLemma.tr _ _ _ q127 (HeckeWeil.Money.NormLemma.ticomm q3 q29)
   have q129 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q3 q5) q128
   have q130 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 40) (@HeckeWeil.Money.NormLemma.tr _ _ q21 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
     (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 39)) (@HeckeWeil.Money.NormLemma.rpnat q5 39))
   have q131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q130
   have q132 := HeckeWeil.Money.NormLemma.tr _ _ _ q131 (HeckeWeil.Money.NormLemma.ticomm q3 q21)
   have q133 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q129 q132
   have q134 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q133
   have q135 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 41)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 41) (@HeckeWeil.Money.NormLemma.tr _ _ q9 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
     (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 40)) (@HeckeWeil.Money.NormLemma.rpnat q5 40))
   have q136 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q135
   have q137 := HeckeWeil.Money.NormLemma.tr _ _ _ q136 (HeckeWeil.Money.NormLemma.ticomm q3 q9)
   have q138 := HeckeWeil.Money.Translate.r_le q4 _ _ _ q134 q137
   have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1250 1250 q10)
   let q143 := HeckeWeil.Money.scale 0 q15
   let q144 := q143 + q17
   have q145 := HeckeWeil.Money.payLeft _ _ _ (q14 + q144) _ q142
   let q146 := HeckeWeil.Money.scale 2500 q36
   let q147 := q146 + HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q148 := q147 + q92
   let q149 := q118 + q148
   have q150 := HeckeWeil.Money.payLeft _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q145)
   have q151 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 0 1250 q15)
   have q152 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q151)
   have q153 := HeckeWeil.Money.payLeft _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q152)
   have q154 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payLeaf 1250 1250 q13)
   let q155 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log 1) + q11
   have q156 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q154)
   have q157 := HeckeWeil.Money.DB.rpPos _ q38 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q38 q38
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q38)))
   have q159 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q158
   have q160 := HeckeWeil.Money.Translate.yes _ _ q159 (Param.r_eq u.base)
   have q161 := HeckeWeil.Money.stepTL _ _ _ q157 (HeckeWeil.Money.flipEq _ _ q160)
   have q162 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q5 20) q161
   have q163 := HeckeWeil.Money.DB.mulPP _ _ q162 (scale_pos c.q)
   have q164 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q163)
   have q165 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q150 q153) (HeckeWeil.Money.payLeft _ _ _ q149 _ q156) q164
   have q166 := HeckeWeil.Money.payLeft _ _ _ q148 _ (@HeckeWeil.Money.payLeft 1250 _ q63 q117 q25 (@HeckeWeil.Money.payRight 1250 _ q26 _ q25 (@HeckeWeil.Money.payLeaf 0 1250 q25)))
   let q167 := HeckeWeil.Money.scale 2500 q13
   let q168 := q103 + (q155 + (q167 + q144))
   let q169 := HeckeWeil.Money.scale 0 q25
   have q170 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeaf 0 1250 q22)
   have q171 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q170)
   let q172 := q23 + q169
   let q173 := q172 + q117
   have q174 := HeckeWeil.Money.payLeft _ _ _ (q173 + q148) _ (@HeckeWeil.Money.payRight 1250 _ _ q103 q15 (@HeckeWeil.Money.payRight 1250 _ _ q155 q15 (@HeckeWeil.Money.payRight 1250 q144 q18 q167 q15 q151)))
   have q175 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q168 _ q171) q174
   have q176 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 40 q161) (scale_pos c.q)
   have q177 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q176)
   have q178 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q168 _ q166) q175 q177
   have q181 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264320000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q182 := HeckeWeil.Money.scale 0 q42
   let q183 := q182 + HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q184 := HeckeWeil.Money.payLeft _ _ _ (q41 + q183) _ (HeckeWeil.Money.payRight _ _ _ q146 _ q181)
   let q185 := q155 + (q167 + q18)
   let q186 := q103 + q185
   have q187 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q184)
   have q188 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264320000 q42
   have q189 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q188
   have q190 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q189)
   have q191 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q190)
   have q192 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 q40
   let q193 := q146 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q194 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q183 _ q192)
   have q195 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q194)
   have q204 := fun (q196 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q197 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q199 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q196 :); have q200 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q197 :); have q203 := (fun (q198 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q201 := (HeckeWeil.Money.stepTL _ _ _ q200 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q198) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q199 q201) :) :);
     (HeckeWeil.Money.refuteLe _ _ q203 :)
   have q205 := HeckeWeil.Money.protectCut _ q204 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q206 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q207 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q208 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q207
   have q209 := HeckeWeil.Money.NormLemma.tr _ _ _ q208 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q210 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q209
   have q211 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q210) (HeckeWeil.Money.NormLemma.rr q38)
   have q212 := HeckeWeil.Money.Translate.yes _ _ q211 (Param.t_big u.base)
   have q213 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q212
   have q214 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q205 q213)
   have q215 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q187 q191) q195 (HeckeWeil.Money.flipEq _ _ q214)
   have q216 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 29481213564112806128308117551369818420019199999999999999999999999999999999999999999999999999999999739318854926316616627783698337873681980984582532 1
   have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883017500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q216)
   let q218 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000 q40
   let q219 := q173 + (q193 + (q218 + q183))
   have q220 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q217)
   let q221 := HeckeWeil.Money.scale 425352958651173079329218259289710264320000 1 + q67
   let q222 := q221 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883017500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q185 + q219
   have q223 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240078572 6931 q222 (q186 + q219) 1 q220
   have q224 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883017500 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q224
   have q226 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payRight _ _ _ q221 _ q225)
   let q227 := q221 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247836878687247062149001463205004517425668737500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q185 + q219
   have q228 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962389100407779053041088399702477807240078572 10000 q222 q227 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q219 _ q226)
   have q229 := HeckeWeil.Money.payLt _ _ _ _ _ _ q223 q228 HeckeWeil.Money.LogConst.lower
   have q230 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785727500 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q230
   have q232 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payRight _ _ _ q221 _ q231)
   let q233 := q221 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785727500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q185 + q219
   have q234 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962394587460945653173811746618022644502488301 10000 q233 q227 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q219 _ q232)
   have q235 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1
   have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785727500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q235)
   have q237 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q236)
   let q238 := HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319705632233918973942356774392261401513222532 1 + q67
   let q239 := q238 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785727500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q240 := q239 + q185
   have q241 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962394587460945653173811746618022644502488301 6932 q233 (q240 + q219) 1 q237
   have q242 := HeckeWeil.Money.payLt _ _ _ _ _ _ q234 q241 HeckeWeil.Money.LogConst.upper
   have q243 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q244 := HeckeWeil.Money.payRight _ _ _ q218 _ (HeckeWeil.Money.payRight _ _ _ q182 _ q243)
   have q245 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q193 _ q244)
   have q246 := HeckeWeil.Money.payRight _ _ _ q173 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 _ _ q193 q42 (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 _ q44 q218 q42
     (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264320000 q182 q43 _ q42 q188)))
   have q247 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q240 _ q245) (HeckeWeil.Money.payRight _ _ _ q240 _ q246) (@HeckeWeil.Money.DB.logPosLe _ q38 (@Real.exp_pos _) q212)
   have q248 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q215 q229) (HeckeWeil.Money.stepTL _ _ _ q242 q247)
   let q249 := q193 + (q218 + q44)
   have q250 := HeckeWeil.Money.payLeft _ _ _ (q173 + q249) _ (@HeckeWeil.Money.payRight 1250 _ q185 q239 q13 (@HeckeWeil.Money.payRight 1250 q19 _ q155 q13 (@HeckeWeil.Money.payLeft 1250 q14 q167 q18 q13
     (HeckeWeil.Money.payLeaf 1250 1250 q13))))
   let q251 := q239 + (q155 + q19)
   have q252 := HeckeWeil.Money.payRight _ _ _ q251 _ (@HeckeWeil.Money.payLeft 1250 q173 _ q249 q33 (@HeckeWeil.Money.payRight 1250 q117 q35 q172 q33 (@HeckeWeil.Money.payLeft 1250 q114 q34 _ q33 (HeckeWeil.Money.payLeaf 0 1250 q33))))
   let q254 := q172 + q35
   have q255 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q45 _ q193 q40 (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264320000 q41 q218 q44 q40 q192))
   have q256 := HeckeWeil.Money.payRight _ _ _ q155 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q18 _ q14 q16 (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q17 _ _ q16
     (@HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 q16)))
   let q257 := q254 + (q193 + q45)
   have q258 := HeckeWeil.Money.payLeft _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q239 _ q256)
   let q260 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q38)
   have q263 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q260) _ (HeckeWeil.Money.payLeaf 0 1 q39)
   have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q263
   let q265 := HeckeWeil.Money.scale 0 q39
   have q266 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payLeaf 1 1 q260)
   have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q266
   have q272 := fun (q259 : q260 = q39) (q261 : q260 ≤ q6) => have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q264 q267 (HeckeWeil.Money.flipEq _ _ q259) :); have q271 := (fun (q262 : q6 < q39) => have q269 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q260 q6 q267 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q261) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q39 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
     (@HeckeWeil.Money.payLeaf 1 1 q6)) q264 q262) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q268 q269) :) :); (HeckeWeil.Money.refuteLt _ _ q271 :)
   have q273 := HeckeWeil.Money.NormLemma.ticomm q38 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q274 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q275 := HeckeWeil.Money.DB.logPosLe _ _ q157 (HeckeWeil.Money.flipEq _ _ q160)
   have q276 := HeckeWeil.Money.protectCut _ q272 (HeckeWeil.Money.DB.rpLog _ _ _ q273 q274) q275
   have q277 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q39) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.DB.mulPP _ _ q205 q213) q276
   have q278 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q251 _ q255) q258 q277
   have q279 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 (Real.log 1)
   let q280 := q14 + (HeckeWeil.Money.scale 1250 q15 + HeckeWeil.Money.scale 850705917302346158658436518579420528640000 q16)
   have q281 := HeckeWeil.Money.payLeft _ _ _ q280 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q279)
   have q282 := HeckeWeil.Money.payLeft _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q239 _ q281)
   have q283 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891004077790530410883997024778072400785727500 425352958651173079329218259289710264320000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q283
   let q285 := q12 + q280
   have q286 := HeckeWeil.Money.payLeft _ _ _ q285 _ (HeckeWeil.Money.payRight _ _ _ q238 _ q284)
   let q287 := q238 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891429430749181583963326243037362111050047500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q285
   have q288 := HeckeWeil.Money.payScale 425352958651173079329218259289710264320000 1 (q239 + q285 + q257) (q287 + q257) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q257 _ q286)
   have q289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q288 (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q257 _ q287 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 _ _ q254 _
     (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264320000 q193 q147 q45 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q181))))
   have q290 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q300 := fun (q291 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q292 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q294 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q291 :); have q295 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q292 :); have q299 := (fun (q293 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q297 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q296 q293 :); have q298 := (HeckeWeil.Money.stepTT _ _ _ q294 (HeckeWeil.Money.stepTL _ _ _ q295 q297) :);
     (HeckeWeil.Money.crash _ q298 :) :); (HeckeWeil.Money.refuteLe _ _ q299 :)
   have q301 := HeckeWeil.Money.protectCut _ q300 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q302 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q290 1) HeckeWeil.Money.DB.onePos q301
   have q303 := HeckeWeil.Money.payRight _ _ _ q12 _ (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q18 _ q14 q16 (@HeckeWeil.Money.payRight 425352958651173079329218259289710264320000 q17 _ _ q16
     (@HeckeWeil.Money.payLeaf 425352958651173079329218259289710264320000 425352958651173079329218259289710264320000 q16)))
   let q304 := q68 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q305 := q254 + (q147 + q45)
   have q306 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payRight _ _ _ q304 _ q303)
   have q307 := HeckeWeil.Money.payLeaf 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 425352958651173079329218259289710264320000 1
   have q308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q307)
   have q309 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q285 _ q308)
   have q310 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623891429430749181583963326243037362111050047500 54445178707350154154139937189082913832960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q310
   have q312 := HeckeWeil.Money.payLeft _ _ _ q285 _ (HeckeWeil.Money.payRight _ _ _ q238 _ q311)
   let q313 := q287 + q305
   have q314 := HeckeWeil.Money.payScale 425352958651173079329218259289710264320000 128 q313 (q238 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q285 + q305) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q305 _ q312)
   have q315 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q306 q309) (HeckeWeil.Money.payNeg _ _ _ _ q314)
   let q316 := q16 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q317 := HeckeWeil.Money.payScale 1250 340282366920938463463374607431768211456 (q304 + q20 + q305) q313 q316 q315
   have q318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29485467093699317859101409733962715522662399999999999999999999999999999999999999999999999999999999739319280279275267800863027556132971691248902532 1) _
     (HeckeWeil.Money.payLeaf 50000 1250 q6)
   have q319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q318
   have q320 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q319)
   have q325 := fun (q321 : 0 < q28) => have q324 := (fun (q322 : q6 ≤ 0) => have q323 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q6) q322 :); (HeckeWeil.Money.absurdLe _ _ q323 q321 :) :);
     (HeckeWeil.Money.refuteLe _ _ q324 :)
   let q327 := HeckeWeil.Money.scale 1 q28
   let q328 := HeckeWeil.Money.scale 100 q6
   let q333 := HeckeWeil.Money.scale 100 q260
   let q334 := HeckeWeil.Money.scale 100 q39 + q333
   let q335 := q49 + q327 + q334
   let q336 := q328 + q327 + q334
   have q337 := HeckeWeil.Money.payScale 1 100 q335 q336 q6 (@HeckeWeil.Money.payLeft 100 _ _ _ q6 (@HeckeWeil.Money.payLeft 100 q49 q328 q327 q6 (@HeckeWeil.Money.payLeaf 0 100 q6)))
   let q338 := q49 + HeckeWeil.Money.scale 2 q28
   have q339 := HeckeWeil.Money.payScale 1 1 q335 (q338 + q334) q28 (@HeckeWeil.Money.payLeft 1 _ _ q334 q28 (@HeckeWeil.Money.payRight 1 q327 _ q49 q28 (@HeckeWeil.Money.payLeaf 1 1 q28)))
   have q341 := HeckeWeil.Money.payLeft _ _ _ q333 _ (HeckeWeil.Money.payLeaf 0 100 q39)
   have q342 := HeckeWeil.Money.payRight _ _ _ q338 _ (@HeckeWeil.Money.payRight 100 q333 _ q265 q260 (@HeckeWeil.Money.payLeaf 100 100 q260))
   have q345 := HeckeWeil.Money.payRight _ _ _ q328 _ (HeckeWeil.Money.payLeaf 1 1 q28)
   have q350 := fun (q326 : q327 = q328) (q329 : q260 = q39) (q330 : q260 ≤ q6) (q331 : 0 < q39) => have q340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q339 (HeckeWeil.Money.flipEq _ _ q326) :);
     have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q338 _ q341) q342 (HeckeWeil.Money.flipEq _ _ q329) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 (@HeckeWeil.Money.payLeft 100 q338 _ _ q6
     (@HeckeWeil.Money.payLeft 100 q49 q328 _ q6 (@HeckeWeil.Money.payLeaf 0 100 q6))) q330 :); have q349 := (fun (q332 : q28 ≤ 0) => have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q345)
     (HeckeWeil.Money.payZero 1 q336) q332 :); have q347 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q39 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q334 _ q39 q341) q331) q346 :);
     have q348 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q340 q343) (HeckeWeil.Money.stepLT _ _ _ q344 q347) :); (HeckeWeil.Money.crash _ q348 :) :); (HeckeWeil.Money.refuteLe _ _ q349 :)
   have q351 := HeckeWeil.Money.protectCut _ q350 (HeckeWeil.Money.DB.mulScale 99 0 q6) (HeckeWeil.Money.DB.rpLog _ _ _ q273 q274) q275 (HeckeWeil.Money.DB.mulPP _ _ q205 q213)
   have q352 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q6) 128 (HeckeWeil.Money.protectCut _ q325 q351)
   have q353 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1250 1250 q36)
   have q354 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q353)
   let q355 := q51 + (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q20
   have q356 := HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999623945874609456531738117466180226445024883007500 2500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 425352958651173079329218259289710264320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q356
   have q358 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q51 _ q357)
   let q359 := q254 + q46
   have q360 := HeckeWeil.Money.payScale 1250 2 (q355 + q359) (q52 + q359) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q359 _ q358)
   have q361 := HeckeWeil.Money.payLeft _ _ _ q46 _ (@HeckeWeil.Money.payLeft 1250 q172 _ q35 q25 (@HeckeWeil.Money.payRight 1250 q169 q26 q23 q25 (@HeckeWeil.Money.payLeaf 0 1250 q25)))
   have q362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q360 (HeckeWeil.Money.payRight _ _ _ q52 _ q361)
   have q363 := HeckeWeil.Money.DB.mulPP _ _ q161 (scale_pos c.q)
   have q364 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q28 2) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q365 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q5 20) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q366 := HeckeWeil.Money.DB.addPN _ _ (HeckeWeil.Money.DB.addPN _ _ q363 q364) q365
   let q371 := HeckeWeil.Money.scale 4 q27
   let q373 := HeckeWeil.Money.scale 4 q30
   let q375 := HeckeWeil.Money.scale 4 q24
   let q376 := HeckeWeil.Money.scale 0 q31
   let q377 := q376 + (q375 + HeckeWeil.Money.scale 4 q32)
   have q378 := HeckeWeil.Money.payLeft _ _ _ q377 _ (@HeckeWeil.Money.payLeft 4 _ _ q373 q27 (@HeckeWeil.Money.payLeaf 8 4 q27))
   let q379 := HeckeWeil.Money.scale 12 q27
   have q380 := HeckeWeil.Money.payRight _ _ _ q379 _ (HeckeWeil.Money.payLeaf 4 4 q30)
   have q381 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q378 (HeckeWeil.Money.payLeft _ _ _ q377 _ q380)
   have q383 := HeckeWeil.Money.payRight _ _ _ q376 _ (@HeckeWeil.Money.payRight 4 _ _ q375 q32 (@HeckeWeil.Money.payLeaf 0 4 q32))
   let q384 := HeckeWeil.Money.scale 8 q30
   let q385 := q379 + q384
   let q386 := HeckeWeil.Money.scale 0 q32
   have q387 := HeckeWeil.Money.payLeft _ _ _ q386 _ (HeckeWeil.Money.payLeaf 4 4 q24)
   let q388 := HeckeWeil.Money.scale 4 q31
   have q389 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payRight _ _ _ q388 _ q387)
   have q390 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ q385 q31 (@HeckeWeil.Money.payLeft 4 q376 _ _ q31 (@HeckeWeil.Money.payLeaf 0 4 q31))) q389
   let q392 := HeckeWeil.Money.scale 8 q24
   let q393 := q388 + (q392 + q386)
   have q394 := HeckeWeil.Money.payLeft _ _ _ q393 _ (@HeckeWeil.Money.payLeft 4 q379 _ q384 q27 (@HeckeWeil.Money.payLeaf 12 4 q27))
   let q397 := HeckeWeil.Money.scale 8 q27
   let q398 := q397 + q384
   have q399 := HeckeWeil.Money.payScale 2 4 (q398 + q393) (HeckeWeil.Money.scale 16 q27 + q384 + q393) q27 (@HeckeWeil.Money.payLeft 8 _ _ q393 q27 (@HeckeWeil.Money.payLeft 8 _ _ q384 q27 (@HeckeWeil.Money.payLeaf 8 8 q27)))
   have q400 := HeckeWeil.Money.payRight _ _ _ q398 _ (@HeckeWeil.Money.payRight 2 _ _ q388 q32 (@HeckeWeil.Money.payRight 2 q386 _ q392 q32 (@HeckeWeil.Money.payLeaf 0 2 q32)))
   let q401 := q397 + q373
   have q402 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payRight 1 _ _ q388 q32 (@HeckeWeil.Money.payRight 1 _ _ q392 q32 (@HeckeWeil.Money.payLeaf 2 1 q32)))
   let q404 := HeckeWeil.Money.scale 3 q32
   have q405 := HeckeWeil.Money.payScale 1 4 (q401 + (q388 + (q375 + q404))) (q401 + (q388 + (q392 + q404))) q24 (@HeckeWeil.Money.payRight 4 _ _ q401 q24 (@HeckeWeil.Money.payRight 4 _ _ q388 q24 (@HeckeWeil.Money.payLeft 4 q375 q392 _ q24
     (HeckeWeil.Money.payLeaf 4 4 q24))))
   have q406 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payRight 1 _ _ q388 q32 (@HeckeWeil.Money.payRight 1 q404 _ q375 q32 (@HeckeWeil.Money.payLeaf 3 1 q32)))
   have q411 := fun (q367 : q31 = q31) (q368 : q32 = q32) (q369 : 0 < q27) (q370 : q371 < q32) (q372 : q373 < q32) => have q382 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ _ q31
     (@HeckeWeil.Money.payLeft 4 _ _ _ q31 (@HeckeWeil.Money.payLeaf 0 4 q31))) q381 (HeckeWeil.Money.weakenEq _ _ q367) :); have q391 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q385 _ q383) q390
     (HeckeWeil.Money.weakenEq _ _ q368) :); have q395 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 4 (q385 + q393)) q394 q369 :); have q396 := (HeckeWeil.Money.stepLT _ _ _ q382
     (HeckeWeil.Money.stepLT _ _ _ q391 q395) :); have q403 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 4 _ _ q30 (@HeckeWeil.Money.payLeft 4 _ q398 _ q30 (@HeckeWeil.Money.payRight 4 q373 q384 q397 q30
     (HeckeWeil.Money.payLeaf 4 4 q30)))) q402 q372 :); have q410 := (fun (q374 : q375 < q32) => have q407 := (HeckeWeil.Money.stepTT _ _ _ q403 (HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q406 q374) :);
     have q408 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q399 q400 q370) q407 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q396 q408) :) :); (HeckeWeil.Money.refuteLt _ _ q410 :)
   let q413 := Real.log q27
   let q414 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q413
   have q419 := fun (q412 : q414 < q36) (q415 : 0 < q32) => have q418 := (fun (q416 : q32 ≤ q371) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q32 q36 (HeckeWeil.Money.Bridge.right q32) _ q371 q414
     (@HeckeWeil.Money.Bridge.dyadic _ q27 q413 (@HeckeWeil.Money.Bridge.right q27) 2) q415 q416) q412 :); (HeckeWeil.Money.refuteLe _ _ q418 :)
   let q421 := q6 + q15
   let q422 := q22 + q15
   let q425 := Real.log q30
   let q428 := Real.log q29
   let q429 := q428 + q15
   let q431 := Real.log q28
   let q432 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q16
   let q434 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q42
   let q451 := HeckeWeil.Money.scale 4 q431
   have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 14196736 q431)
   let q455 := HeckeWeil.Money.scale 14196736 q16
   let q456 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q15
   let q457 := q456 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q413
   let q458 := HeckeWeil.Money.scale 28393472 (Real.log 1) + q457
   have q459 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q455 _ q454)
   let q460 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001176568360 q6
   let q461 := HeckeWeil.Money.scale 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q39
   let q462 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094320258 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461
   let q463 := HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462
   let q464 := q460 + q463
   let q465 := HeckeWeil.Money.scale 3549184 q428
   let q466 := HeckeWeil.Money.scale 3549184 q425
   let q467 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q22
   let q468 := q466 + q467
   let q469 := q465 + q468
   let q470 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q25
   let q471 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q36
   let q472 := HeckeWeil.Money.scale 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q260
   let q473 := q471 + q472
   let q474 := q470 + q473
   let q475 := q469 + q474
   let q476 := HeckeWeil.Money.scale 14196736 q40
   let q477 := HeckeWeil.Money.scale 14196736 q42
   let q478 := q476 + q477
   let q479 := HeckeWeil.Money.scale 14196736 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q478
   let q480 := q479 + (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q481 := q475 + q480
   have q482 := HeckeWeil.Money.payLeft _ _ _ q481 _ (HeckeWeil.Money.payRight _ _ _ q464 _ q459)
   let q483 := HeckeWeil.Money.scale 0 q431
   let q484 := q455 + (q483 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q485 := q458 + q484
   let q486 := q464 + q485
   let q487 := HeckeWeil.Money.scale 14196736 q431 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q488 := q455 + q487
   let q489 := q458 + q488
   let q490 := q464 + q489
   have q491 := HeckeWeil.Money.payScale 3549184 4 (q486 + q481) (q490 + q481) q431 q482
   have q492 := HeckeWeil.Money.payLeft _ _ _ q480 _ (@HeckeWeil.Money.payLeft 3549184 q469 _ q474 q428 (@HeckeWeil.Money.payLeft 3549184 q465 _ q468 q428 (@HeckeWeil.Money.payLeaf 3549184 3549184 q428)))
   have q494 := HeckeWeil.Money.payLeft _ _ _ q485 _ (@HeckeWeil.Money.payLeft 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001176568360 _ q460 q463 q6
     (@HeckeWeil.Money.payRight 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001176568360 q49 _ _ q6
     (@HeckeWeil.Money.payLeaf 0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001176568360 q6)))
   let q495 := HeckeWeil.Money.scale 7098368 q428
   let q496 := q495 + q468
   let q497 := q496 + q474 + q480
   let q498 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q49 + q463 + q485
   have q499 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 40 (q498 + q497) (q486 + q497) q6 (HeckeWeil.Money.payLeft _ _ _ q497 _ q494)
   have q500 := HeckeWeil.Money.payLeft _ _ _ q474 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q468 _ q495 q22
     (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q467 _ q466 q22
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q22)))
   have q501 := HeckeWeil.Money.payRight _ _ _ q498 _ (HeckeWeil.Money.payLeft _ _ _ q480 _ q500)
   have q503 := HeckeWeil.Money.payLeaf 0 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q504 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q503)
   let q505 := q495 + (q466 + HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058828418 q22)
   let q506 := q505 + q474
   let q507 := q506 + q480
   have q508 := HeckeWeil.Money.payLeft _ _ _ q507 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q504)
   let q509 := HeckeWeil.Money.scale 0 1 + q49
   let q510 := q509 + q463
   let q511 := q510 + q485
   let q512 := q511 + q507
   have q513 := HeckeWeil.Money.payScale 14196736 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q512 (q498 + q507) 1 q508
   have q514 := HeckeWeil.Money.payLeft _ _ _ q485 _ (@HeckeWeil.Money.payRight 14196736 q463 _ q509 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q462 _ (@HeckeWeil.Money.payLeaf 14196736 14196736 _)))
   have q515 := HeckeWeil.Money.payScale 14196736 1 q512 (q509 + (HeckeWeil.Money.scale 28393472
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462) + q485 + q507)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q507 _ q514)
   have q517 := HeckeWeil.Money.payLeaf 14196736 14196736 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q518 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q517
   have q519 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q518)
   have q521 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payLeft 28393472 q458 _ q484 _ (@HeckeWeil.Money.payLeft 28393472 _ _ q457 _ (@HeckeWeil.Money.payLeaf 28393472 28393472 _)))
   have q522 := HeckeWeil.Money.payLeft _ _ _ (q506 + (q479 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q521
   have q526 := HeckeWeil.Money.payLeaf 0 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q526
   have q528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q527
   have q529 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q528)
   let q530 := HeckeWeil.Money.scale 56786944 (Real.log 1) + q457
   let q531 := q510 + (q530 + q484)
   let q532 := q506 + (q479 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q533 := HeckeWeil.Money.payScale 14196736 1 (q531 + q532) (q531 + (q506 + (q479 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q531 _ q529)
   have q534 := HeckeWeil.Money.payLeaf 0 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q534
   have q536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q535
   have q537 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q536)
   have q538 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q533 (HeckeWeil.Money.payRight _ _ _ q531 _ q537)
   have q539 := HeckeWeil.Money.payLeaf 14196736 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q540 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q483 _ q539)
   have q541 := HeckeWeil.Money.payRight _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q530 _ q540)
   have q543 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q544 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q461 _ q543)
   let q545 := q455 + (q483 + HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q546 := HeckeWeil.Money.scale 42590208 (Real.log 1) + q457 + q545
   have q547 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q509 _ q544)
   let q548 := HeckeWeil.Money.scale 14196736
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461)
   let q549 := q509 + q548 + q546
   have q550 := HeckeWeil.Money.payScale 14196736 2 (q549 + q532) (q510 + q546 + q532) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q532 _ q547)
   have q551 := HeckeWeil.Money.payRight _ _ _ q510 _ (@HeckeWeil.Money.payLeft 14196736 _ q530 q545 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q457 _ (@HeckeWeil.Money.payLeaf 42590208 14196736 _)))
   have q552 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q550 (HeckeWeil.Money.payLeft _ _ _ q532 _ q551)
   have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q534
   have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q553
   have q555 := HeckeWeil.Money.payRight _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q479 _ q554)
   have q557 := HeckeWeil.Money.payLeaf 0 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q39
   have q558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q557
   have q559 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q558
   have q560 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q509 _ q559)
   let q561 := q479 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q562 := HeckeWeil.Money.payLeft _ _ _ (q506 + q561) _ q560
   have q563 := HeckeWeil.Money.payRight _ _ _ q505 _ (@HeckeWeil.Money.payRight 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q473 _ q470 q260
     (@HeckeWeil.Money.payRight 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q472 _ q471 q260
     (@HeckeWeil.Money.payLeaf 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q260)))
   let q564 := HeckeWeil.Money.scale 14196736
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q265)
   let q565 := q509 + q564
   have q566 := HeckeWeil.Money.payRight _ _ _ (q565 + q546) _ (HeckeWeil.Money.payLeft _ _ _ q561 _ q563)
   have q569 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42590208 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 _ _ q456 q413
     (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q413))
   have q570 := HeckeWeil.Money.payRight _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q569)
   let q571 := q471 + HeckeWeil.Money.scale 7987200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002287209934 q260
   let q572 := q470 + q571
   let q573 := q505 + q572 + q561
   let q574 := HeckeWeil.Money.scale 0 q413
   let q575 := HeckeWeil.Money.scale 42590208 (Real.log 1) + (q456 + q574)
   have q576 := HeckeWeil.Money.payLeft _ _ _ (q575 + q545) _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q509 _ q564 q6
     (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q49 _ _ q6
     (@HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q6)))
   have q577 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42590208 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q456 _ q574 q15
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q15))
   let q578 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q6
   let q579 := HeckeWeil.Money.scale 0 1 + q578
   let q580 := q579 + q564
   have q581 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q577)
   have q582 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q573 _ q576) (HeckeWeil.Money.payLeft _ _ _ q573 _ q581)
   have q584 := HeckeWeil.Money.payLeft _ _ _ q572 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q468 _ q495 q22
     (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q467 _ q466 q22
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q22)))
   let q585 := HeckeWeil.Money.scale 42590208 (Real.log 1) + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036512577 q15 + q574)
   let q586 := q580 + (q585 + q545)
   have q587 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q561 _ q584)
   have q588 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42590208 (Real.log 1)) _
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 _ _ q574 q15
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036512577 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q15))
   have q589 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q545 _ q588)
   have q590 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q587 (HeckeWeil.Money.payLeft _ _ _ q573 _ q589)
   have q591 := HeckeWeil.Money.payLeft _ _ _ q561 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q572 _ q496 q25
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q470 _ q571 q25
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q25)))
   have q593 := HeckeWeil.Money.payLeaf 0 14196736 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q594 := HeckeWeil.Money.payLeft _ _ _ (q476 + q182) _ q593
   have q595 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q594
   let q596 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058828418 q25
   let q597 := q596 + q571
   let q598 := q496 + q597
   have q599 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payRight _ _ _ q598 _ q595)
   have q600 := HeckeWeil.Money.payRight _ _ _ q476 _ (HeckeWeil.Money.payLeaf 0 14196736 q42)
   have q601 := HeckeWeil.Money.payRight 14196736 (q476 + q182) q478 (HeckeWeil.Money.scale 14196736 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q42 q600
   have q602 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q601
   have q603 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payRight _ _ _ q598 _ q602)
   have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 14196736 q476 _ q182 q40 (@HeckeWeil.Money.payLeaf 14196736 14196736 q40))
   have q605 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q604
   have q606 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payRight _ _ _ q598 _ q605)
   let q610 := HeckeWeil.Money.scale 0 q16
   have q611 := HeckeWeil.Money.payRight _ _ _ q610 _ (HeckeWeil.Money.payRight _ _ _ q483 _ q539)
   have q612 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payRight _ _ _ q585 _ q611)
   let q613 := HeckeWeil.Money.scale 28393472 q40
   let q614 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q613 + q182)
   let q615 := q614 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q616 := q598 + q615
   have q617 := HeckeWeil.Money.payRight _ _ _ q580 _ (@HeckeWeil.Money.payRight 14196736 _ q545 q585 q16 (@HeckeWeil.Money.payLeft 14196736 q610 q455 _ q16 (@HeckeWeil.Money.payLeaf 0 14196736 q16)))
   have q618 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q612) (HeckeWeil.Money.payLeft _ _ _ q616 _ q617)
   have q619 := HeckeWeil.Money.payRight _ _ _ q585 _ (HeckeWeil.Money.payRight _ _ _ q610 _ q454)
   have q620 := HeckeWeil.Money.payLeft _ _ _ q616 _ (HeckeWeil.Money.payRight _ _ _ q580 _ q619)
   have q622 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payLeaf 3549184 3549184 q428)
   have q623 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payLeft _ _ _ q597 _ q622)
   let q624 := q610 + q487
   let q625 := q575 + q624
   let q626 := q580 + q625
   have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42590208 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 3549184 q456 _ q574 q15
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 3549184 q15))
   have q628 := HeckeWeil.Money.payRight _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q627)
   have q629 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q626 _ q623) (HeckeWeil.Money.payLeft _ _ _ q616 _ q628)
   have q630 := HeckeWeil.Money.payLeft _ _ _ q597 _ (@HeckeWeil.Money.payRight 3549184 q468 _ q465 q425 (@HeckeWeil.Money.payLeft 3549184 q466 _ q467 q425 (@HeckeWeil.Money.payLeaf 3549184 3549184 q425)))
   have q631 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q630)
   have q633 := HeckeWeil.Money.payLeaf 65926786 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q634 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q265 _ q633)
   have q635 := HeckeWeil.Money.payLeft _ _ _ q625 _ (HeckeWeil.Money.payRight _ _ _ q579 _ q634)
   let q636 := q465 + (HeckeWeil.Money.scale 7098368 q425 + q467)
   let q637 := q636 + q597
   let q638 := q637 + q615
   let q639 := HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 65926786 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q265)
   let q640 := q579 + q639 + q625 + q638
   have q641 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q640 (q626 + q638) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q638 _ q635)
   have q642 := HeckeWeil.Money.payLeft _ _ _ q638 _ (@HeckeWeil.Money.payLeft 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q625 _
     (@HeckeWeil.Money.payLeft 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q579 _ q639 _
     (@HeckeWeil.Money.payLeft 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q578 _ q503)))
   let q643 := HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q578
   let q644 := q643 + q639 + q625 + q638
   have q645 := HeckeWeil.Money.payScale 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q640 q644 1 q642
   have q647 := HeckeWeil.Money.payLeaf 0 65926786 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q265 _ q647)
   have q649 := HeckeWeil.Money.payLeft _ _ _ q625 _ (HeckeWeil.Money.payRight _ _ _ q643 _ q648)
   let q650 := HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q265)
   let q651 := q643 + q650 + q625
   let q652 := q651 + q638
   have q653 := HeckeWeil.Money.payScale 3466 19021 q652 q644 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q638 _ q649)
   have q654 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q526
   have q655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q654
   have q656 := HeckeWeil.Money.payRight _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q614 _ q655)
   have q657 := HeckeWeil.Money.payScale 3466 4096 q652 (q651 + (q637 + (q614 + (HeckeWeil.Money.scale 28393472 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q651 _ q656)
   have q658 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payLeaf 0 14196736 q42)
   have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q658
   have q660 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q659
   have q661 := HeckeWeil.Money.payRight _ _ _ q651 _ (HeckeWeil.Money.payRight _ _ _ q637 _ q660)
   have q663 := HeckeWeil.Money.payRight _ _ _ q596 _ (@HeckeWeil.Money.payRight 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q472 _ q471 q260
     (@HeckeWeil.Money.payLeaf 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q260))
   let q664 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q613 + q477) + (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q665 := HeckeWeil.Money.payLeft _ _ _ q664 _ (HeckeWeil.Money.payRight _ _ _ q636 _ q663)
   have q666 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 q6
   have q667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141967360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q666
   have q668 := HeckeWeil.Money.payLeft 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 (q643 + q650) (q460 + q650) q625 q6 (HeckeWeil.Money.payLeft _ _ _ q650 _ q667)
   let q669 := q636 + (q596 + q473) + q664
   have q673 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q557
   have q674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q673
   have q675 := HeckeWeil.Money.payLeft _ _ _ q625 _ (HeckeWeil.Money.payRight _ _ _ q460 _ q674)
   have q677 := HeckeWeil.Money.payLeft _ _ _ q664 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q474 _ q636 q25
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q470 q596 q473 q25
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q25)))
   let q678 := q460 + (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q461))
   let q679 := q678 + q625
   have q680 := HeckeWeil.Money.payRight _ _ _ q636 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q473 _ q470 q36
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q471 _ q472 q36
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029414209 q36)))
   have q681 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q680)
   have q683 := HeckeWeil.Money.payLeft _ _ _ (q470 + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062377602 q36 + q472)) _
     (@HeckeWeil.Money.payRight 3549184 q468 _ q465 q425 (@HeckeWeil.Money.payLeft 3549184 q466 _ q467 q425 (@HeckeWeil.Money.payLeaf 3549184 3549184 q425)))
   have q684 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q683)
   have q685 := HeckeWeil.Money.payRight _ _ _ q469 _ (@HeckeWeil.Money.payRight 3549184 _ _ q470 q36 (@HeckeWeil.Money.payLeft 3549184 _ _ q472 q36
     (@HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062377602 3549184 q36)))
   have q686 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q685)
   have q688 := HeckeWeil.Money.payLeft _ _ _ q477 _ (HeckeWeil.Money.payLeaf 14196736 14196736 q40)
   have q689 := HeckeWeil.Money.payRight 14196736 q478 (q613 + q477) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q40 q688
   have q690 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q689
   let q691 := q469 + (q470 + (HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786 q36 + q472))
   have q692 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payRight _ _ _ q691 _ q690)
   have q693 := HeckeWeil.Money.payLeft _ _ _ q487 _ (HeckeWeil.Money.payLeaf 0 14196736 q16)
   have q694 := HeckeWeil.Money.payRight _ _ _ q678 _ (HeckeWeil.Money.payRight _ _ _ q575 _ q693)
   let q695 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q478 + (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q696 := HeckeWeil.Money.payLeft _ _ _ (q691 + q695) _ q694
   have q697 := HeckeWeil.Money.payRight _ _ _ q469 _ (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q473 _ q470 q36
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q471 _ q472 q36
     (@HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q36)))
   let q698 := q575 + q488
   let q699 := q678 + q698
   have q700 := HeckeWeil.Money.payRight _ _ _ q699 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q697)
   have q701 := HeckeWeil.Money.payLeaf 0 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065926786 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q702 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q461 _ q701)
   have q703 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payRight _ _ _ q460 _ q702)
   let q704 := q475 + q695
   let q705 := q460 + q548
   have q706 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 2 (q699 + q704) (q705 + q698 + q704) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q704 _ q703)
   have q707 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q706 (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 _ _ q704 q413
     (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q698 _ q705 q413
     (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032963393 q575 _ q488 q413 q569)))
   have q708 := HeckeWeil.Money.payRight _ _ _ q705 _ (@HeckeWeil.Money.payLeft 14196736 q458 _ q488 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q457 _ (@HeckeWeil.Money.payLeaf 28393472 14196736 _)))
   have q709 := HeckeWeil.Money.payScale 14196736 2 (q705 + q489 + q704) (q490 + q704) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 28393472 _ q490 q704 _ (@HeckeWeil.Money.payLeft 28393472 q705 q464 q489 _
     (@HeckeWeil.Money.payRight 28393472 q548 q463 q460 _ q544)))
   have q710 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q593)
   have q711 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q710)
   have q720 := fun (q420 : q22 = HeckeWeil.Money.scale 40 q6 → q260 = q39 → q413 = q421 → q25 = q422 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q260 ≤ q6 → 0 < q39 → q25 < q36 → q36 ≤ q414 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q423 : q40 ≤ q16) (q424 : q425 < q36) (q426 : q25 < q36)
     (q427 : q425 = q429) (q430 : q431 = q432) (q433 : q40 = q434) (q435 : 0 < q39) (q436 : q25 = q422) (q437 : q413 = q421) (q438 : q260 ≤ q6) (q439 : q260 = q39) (q440 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q441 : HeckeWeil.Money.scale 19021 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q442 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q443 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q444 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q445 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q446 : Real.log 1 = 0) (q447 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q448 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q449 : q22 = HeckeWeil.Money.scale 40 q6) (q450 : q428 = q451) (q452 : @LT.lt ℝ _ 0 1) => have q493 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q491 (HeckeWeil.Money.payRight _ _ _ q486 _ q492) (HeckeWeil.Money.flipEq _ _ q450) :);
     have q502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q499 q501 (HeckeWeil.Money.flipEq _ _ q449) :); have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q513 q515 (@HeckeWeil.Money.flipEq _ _ q448) :);
     have q520 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q507 _ q514) (HeckeWeil.Money.payRight _ _ _ q511 _ q519) (@HeckeWeil.Money.flipEq _ _ q447) :); have q523 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 28393472 _) q522 (HeckeWeil.Money.flipEq _ _ q446) :); have q524 := (HeckeWeil.Money.stepLL _ _ _ q516 (HeckeWeil.Money.stepLL _ _ _ q520 q523) :); have q525 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q493 q502) q524 :); have q542 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q538 (HeckeWeil.Money.payLeft _ _ _ q532 _ q541) (@HeckeWeil.Money.flipEq _ _ q443) :);
     have q556 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q552 (HeckeWeil.Money.payRight _ _ _ q549 _ q555) (@HeckeWeil.Money.flipEq _ _ q442) :); have q567 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q562 q566 (HeckeWeil.Money.flipEq _ _ q439) :);
     have q568 := (HeckeWeil.Money.stepLL _ _ _ q542 (HeckeWeil.Money.stepLL _ _ _ q556 q567) :); have q583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q573 _ q570) q582 (HeckeWeil.Money.weakenEq _ _ q437) :);
     have q592 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q590 (HeckeWeil.Money.payRight _ _ _ q586 _ q591) (HeckeWeil.Money.flipEq _ _ q436) :); have q607 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q599 q603) q606 (HeckeWeil.Money.flipEq _ _ q433) :); have q608 := (HeckeWeil.Money.stepLL _ _ _ q583 (HeckeWeil.Money.stepLL _ _ _ q592 q607) :); have q609 := (HeckeWeil.Money.stepLL _ _ _ q525
     (HeckeWeil.Money.stepLL _ _ _ q568 q608) :); have q621 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q618 q620 (HeckeWeil.Money.flipEq _ _ q430) :); have q632 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q629 q631
     (HeckeWeil.Money.flipEq _ _ q427) :); have q646 := (HeckeWeil.Money.stepLT _ _ _ q632 (HeckeWeil.Money.payLt _ _ _ _ _ _ q641 q645 q444) :); have q662 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 14196736 _ _ q651 _
     (@HeckeWeil.Money.payRight 14196736 _ _ q637 _ (@HeckeWeil.Money.payRight 14196736 _ _ q614 _ q518))) q661 q440 :); have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q651 _ q665)
     (HeckeWeil.Money.payLeft _ _ _ q669 _ q668) q438 :); have q671 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q653 q657 q441) (HeckeWeil.Money.stepLL _ _ _ q662 q670) :); have q672 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q621 q646) q671 :); have q676 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 3993600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001143604967 _) (HeckeWeil.Money.payLeft _ _ _ q669 _ q675) q435 :);
     have q682 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q679 _ q677) q681 q426 :); have q687 := (HeckeWeil.Money.stepTT _ _ _ q682 (HeckeWeil.Money.payLt _ _ _ _ _ _ q684 q686 q424) :); have q719 := (fun
     (q453 : q36 ≤ q414) => have q712 := (q420 q449 q439 q437 q436 q445 q438 q435 q426 q453 :); have q713 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q290 2) q452 q712 :); have q714 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q708)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q709 q711) q713 :); have q715 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q700 q707 q453) q714 :); have q716 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q692 q696 q423) q715 :); have q717 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q676 q687) q716 :); have q718 := (HeckeWeil.Money.stepLT _ _ _ q609
     (HeckeWeil.Money.stepTT _ _ _ q672 q717) :); (HeckeWeil.Money.crash _ q718 :) :); (HeckeWeil.Money.refuteLe _ _ q719 :)
   have q731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 354480 q6)
   let q732 := HeckeWeil.Money.scale 8862 q15
   let q733 := HeckeWeil.Money.scale 345618 q39 + q732
   let q734 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q733
   let q735 := HeckeWeil.Money.scale 8862 q413
   let q736 := HeckeWeil.Money.scale 8862 q22
   let q737 := HeckeWeil.Money.scale 8862 q25
   let q738 := HeckeWeil.Money.scale 8862 q36
   let q739 := q738 + HeckeWeil.Money.scale 345618 q260
   let q740 := q737 + q739
   let q741 := q735 + q736 + q740
   have q742 := HeckeWeil.Money.payLeft _ _ _ q741 _ (HeckeWeil.Money.payLeft _ _ _ q734 _ q731)
   let q743 := HeckeWeil.Money.scale 6931 1 + q49
   let q744 := q743 + q734
   have q745 := HeckeWeil.Money.payScale 8862 40 (q744 + q741) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 354480 q6 + q734 + q741) q6 q742
   have q746 := HeckeWeil.Money.payRight _ _ _ q744 _ (@HeckeWeil.Money.payLeft 8862 _ _ q740 q22 (@HeckeWeil.Money.payRight 8862 q736 _ q735 q22 (@HeckeWeil.Money.payLeaf 8862 8862 q22)))
   have q748 := HeckeWeil.Money.payLeft _ _ _ q732 _ (HeckeWeil.Money.payLeaf 0 345618 q39)
   have q749 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q748
   let q750 := HeckeWeil.Money.scale 17724 q22
   let q751 := q735 + q750
   have q752 := HeckeWeil.Money.payLeft _ _ _ (q751 + q740) _ (HeckeWeil.Money.payRight _ _ _ q743 _ q749)
   have q753 := HeckeWeil.Money.payRight _ _ _ q751 _ (@HeckeWeil.Money.payRight 345618 q739 _ q737 q260 (@HeckeWeil.Money.payRight 345618 _ _ q738 q260 (@HeckeWeil.Money.payLeaf 345618 345618 q260)))
   let q754 := q265 + q732
   let q755 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q754
   let q756 := q743 + q755
   have q758 := HeckeWeil.Money.payLeft _ _ _ q750 _ (HeckeWeil.Money.payLeaf 0 8862 q413)
   let q759 := q738 + HeckeWeil.Money.scale 691236 q260
   let q760 := q737 + q759
   have q761 := HeckeWeil.Money.payRight _ _ _ q756 _ (HeckeWeil.Money.payLeft _ _ _ q760 _ q758)
   let q762 := q574 + q750 + q760
   have q763 := HeckeWeil.Money.payLeft _ _ _ q762 _ (@HeckeWeil.Money.payLeft 8862 q743 _ q755 q6 (@HeckeWeil.Money.payRight 8862 q49 _ _ q6 (@HeckeWeil.Money.payLeaf 0 8862 q6)))
   have q764 := HeckeWeil.Money.payRight _ _ _ q265 _ (HeckeWeil.Money.payLeaf 8862 8862 q15)
   have q765 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q764
   let q766 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 8862 q6
   have q767 := HeckeWeil.Money.payLeft _ _ _ q762 _ (HeckeWeil.Money.payRight _ _ _ q766 _ q765)
   have q769 := HeckeWeil.Money.payRight _ _ _ q574 _ (HeckeWeil.Money.payLeaf 8862 8862 q22)
   let q770 := q766 + q755
   have q771 := HeckeWeil.Money.payRight _ _ _ q770 _ (HeckeWeil.Money.payLeft _ _ _ q760 _ q769)
   let q772 := q574 + q736
   have q773 := HeckeWeil.Money.payRight _ _ _ q772 _ (@HeckeWeil.Money.payLeft 8862 q737 _ q759 q25 (@HeckeWeil.Money.payLeaf 8862 8862 q25))
   let q775 := HeckeWeil.Money.scale 17724 q25
   let q776 := q772 + (q775 + q759)
   have q777 := HeckeWeil.Money.payLeft _ _ _ q776 _ (@HeckeWeil.Money.payLeft 6931 _ q766 q755 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let q778 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8862 q6
   let q779 := q778 + q755 + q776
   have q780 := HeckeWeil.Money.payScale 1 6931 q779 (q770 + q776) 1 q777
   have q781 := HeckeWeil.Money.payLeft _ _ _ q776 _ (@HeckeWeil.Money.payRight 10000 q755 _ q778 _ (@HeckeWeil.Money.payLeft 10000 _ _ q754 _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
   let q782 := HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q754
   let q783 := q778 + q782
   have q784 := HeckeWeil.Money.payScale 1 10000 q779 (q783 + q776) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q781
   have q787 := HeckeWeil.Money.payRight _ _ _ q775 _ (@HeckeWeil.Money.payRight 345618 _ _ q738 q260 (@HeckeWeil.Money.payLeaf 345618 345618 q260))
   have q788 := HeckeWeil.Money.payRight _ _ _ q783 _ (HeckeWeil.Money.payRight _ _ _ q772 _ q787)
   have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 8862 345618 q6)
   let q790 := q772 + (q775 + q739)
   have q791 := HeckeWeil.Money.payLeft _ _ _ q790 _ (HeckeWeil.Money.payLeft _ _ _ q782 _ q789)
   let q792 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 354480 q6
   have q793 := HeckeWeil.Money.payZero 345618 (q792 + q782 + q790)
   have q794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q748
   have q795 := HeckeWeil.Money.payLeft _ _ _ q790 _ (HeckeWeil.Money.payRight _ _ _ q792 _ q794)
   let q797 := q792 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q733)
   have q798 := HeckeWeil.Money.payRight _ _ _ q797 _ (@HeckeWeil.Money.payRight 8862 q740 _ q772 q25 (@HeckeWeil.Money.payLeft 8862 q737 q775 q739 q25 (@HeckeWeil.Money.payLeaf 8862 8862 q25)))
   have q799 := HeckeWeil.Money.payRight _ _ _ q772 _ (@HeckeWeil.Money.payRight 8862 q739 _ q737 q36 (@HeckeWeil.Money.payLeft 8862 q738 _ _ q36 (@HeckeWeil.Money.payLeaf 8862 8862 q36)))
   have q801 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q802 := HeckeWeil.Money.payRight _ _ _ q792 _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q801)
   let q803 := q772 + q740
   let q804 := q792 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q733)
   have q805 := HeckeWeil.Money.payScale 8862 2 (q797 + q803) (q804 + q803) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q803 _ q802)
   have q806 := HeckeWeil.Money.payRight _ _ _ q804 _ (@HeckeWeil.Money.payLeft 8862 q772 _ q740 q413 (@HeckeWeil.Money.payLeft 8862 q574 q735 q736 q413 (HeckeWeil.Money.payLeaf 0 8862 q413)))
   have q808 := HeckeWeil.Money.payLeft _ _ _ q741 _ (@HeckeWeil.Money.payRight 27724 q734 _ q792 _ (@HeckeWeil.Money.payLeft 27724 _ _ q733 _ (@HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q809 := HeckeWeil.Money.payScale 6931 4 (q792 + q734 + q741) (q804 + q741) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q808
   have q810 := HeckeWeil.Money.payLeft _ _ _ q741 _ (@HeckeWeil.Money.payLeft 6931 q792 _ q734 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have q815 := fun (q721 : q22 = HeckeWeil.Money.scale 40 q6) (q722 : q260 = q39) (q723 : q413 = q421) (q724 : q25 = q422) (q725 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q726 : q260 ≤ q6) (q727 : 0 < q39) (q728 : q25 < q36) (q729 : q36 ≤ q414) => have q747 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q745 q746 (HeckeWeil.Money.flipEq _ _ q721) :); have q757 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q752
     (HeckeWeil.Money.payRight _ _ _ q756 _ q753) (HeckeWeil.Money.flipEq _ _ q722) :); have q768 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q761 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q763 q767) (HeckeWeil.Money.weakenEq _ _ q723) :);
     have q774 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q771 q767) (HeckeWeil.Money.payRight _ _ _ q770 _ q773) (HeckeWeil.Money.flipEq _ _ q724) :); have q785 := (HeckeWeil.Money.stepLT _ _ _ q774
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q780 q784 q725) :); have q786 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q747 q757) (HeckeWeil.Money.stepLT _ _ _ q768 q785) :); have q796 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q788 q791 q726) (HeckeWeil.Money.payLt _ _ _ _ _ _ q793 q795 q727) :); have q800 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q798 (HeckeWeil.Money.payRight _ _ _ q797 _ q799) q728 :);
     have q807 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q797 _ q799) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q805 q806) q729 :); have q814 := (fun (q730 : HeckeWeil.Money.scale 4 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q811 := (HeckeWeil.Money.stepLT _ _ _ q807 (HeckeWeil.Money.payLt _ _ _ _ _ _ q809 q810 q730) :); have q812 := (HeckeWeil.Money.stepTT _ _ _ q796
     (HeckeWeil.Money.stepTT _ _ _ q800 q811) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q786 q812) :) :); (HeckeWeil.Money.refuteLt _ _ q814 :)
   have q816 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 4 q351) (scale_pos c.q)
   let q822 := HeckeWeil.Money.scale 0 q30
   have q823 := HeckeWeil.Money.payLeft _ _ _ q822 _ (HeckeWeil.Money.payLeaf 0 1 q27)
   let q824 := HeckeWeil.Money.scale 1 q31
   let q825 := HeckeWeil.Money.scale 1 q32
   let q826 := q824 + (HeckeWeil.Money.scale 1 q24 + q825)
   let q827 := HeckeWeil.Money.scale 1 q27
   have q828 := HeckeWeil.Money.payRight _ _ _ q827 _ (HeckeWeil.Money.payLeaf 0 1 q30)
   have q829 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q823) (HeckeWeil.Money.payLeft _ _ _ q826 _ q828)
   have q831 := HeckeWeil.Money.payLeft _ _ _ q825 _ (HeckeWeil.Money.payLeaf 0 1 q24)
   have q832 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q31) _ q831
   let q833 := HeckeWeil.Money.scale 0 q27 + q822
   have q834 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q31 (@HeckeWeil.Money.payLeft 1 q824 _ _ q31 (@HeckeWeil.Money.payLeaf 1 1 q31))) (HeckeWeil.Money.payRight _ _ _ q833 _ q832)
   let q835 := HeckeWeil.Money.scale 0 q24
   have q836 := HeckeWeil.Money.payRight _ _ _ q835 _ (HeckeWeil.Money.payLeaf 1 1 q32)
   have q837 := HeckeWeil.Money.payRight _ _ _ q833 _ (HeckeWeil.Money.payRight _ _ _ q824 _ q836)
   let q839 := q827 + q822
   let q840 := HeckeWeil.Money.scale 2 q32
   have q841 := HeckeWeil.Money.payZero 1 (q839 + (q824 + (q835 + q840)))
   have q842 := HeckeWeil.Money.payLeft _ _ _ q840 _ (HeckeWeil.Money.payLeaf 0 1 q24)
   have q843 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payRight _ _ _ q824 _ q842)
   have q849 := fun (q817 : q31 = q31) (q818 : q32 = q32) (q819 : 0 < q27) (q820 : 0 < q24) => have q830 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q829 (@HeckeWeil.Money.payRight 1 q826 _ _ q31 (@HeckeWeil.Money.payLeft 1 q824 _ _ q31
     (@HeckeWeil.Money.payLeaf 1 1 q31))) (HeckeWeil.Money.flipEq _ _ q817) :); have q838 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q834 q837 (HeckeWeil.Money.flipEq _ _ q818) :); have q848 := (fun (q821 : q32 ≤ q30) =>
     have q844 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q826 _ q839 q32 (@HeckeWeil.Money.payRight 1 _ _ q824 q32 (@HeckeWeil.Money.payRight 1 q825 q840 _ q32 (HeckeWeil.Money.payLeaf 1 1 q32))))
     (HeckeWeil.Money.payLeft _ _ _ q826 _ q828) q821 :); have q845 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q841 q843 q820) q844 :); have q846 := (HeckeWeil.Money.stepTT _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q27 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q833 _ _ q27 q823) q819) q845 :); have q847 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q830 q838) q846 :);
     (HeckeWeil.Money.crash _ q847 :) :); (HeckeWeil.Money.refuteLe _ _ q848 :)
   have q850 := HeckeWeil.Money.protectCut _ q849 (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.NormLemma.rr q32) q363 q176
   have q851 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q30) _ _ _ (HeckeWeil.Money.Bridge.right q32) q816 q850
   have q863 := fun (q852 : q31 = q31) (q853 : q32 = q32) (q854 : 0 < q27) (q855 : 0 < q30) => have q857 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q829 (@HeckeWeil.Money.payRight 1 q826 _ q833 q31 (@HeckeWeil.Money.payLeft 1 q824 _ _ q31
     (@HeckeWeil.Money.payLeaf 1 1 q31))) (HeckeWeil.Money.flipEq _ _ q852) :); have q858 := (HeckeWeil.Money.stepLL _ _ _ q857 (@HeckeWeil.Money.payLe 1 _ _ _ q32 q32 q834 q837 (@HeckeWeil.Money.flipEq q32 q32 q853)) :); have q862 := (fun
     (q856 : q32 ≤ q24) => have q859 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q30 q841 (@HeckeWeil.Money.payLeft 1 q839 _ _ q30 q828) q855) (@HeckeWeil.Money.payLe 1 _ _ _ q32 q24
     (@HeckeWeil.Money.payRight 1 _ _ _ q32 (HeckeWeil.Money.payRight _ _ _ q824 _ q836)) (@HeckeWeil.Money.payRight 1 _ q826 _ q24 (@HeckeWeil.Money.payRight 1 _ _ q824 q24 q831)) q856) :); have q860 := (HeckeWeil.Money.stepTT _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q27 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q833 q839 _ q27 q823) q854) q859 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q858 q860) :) :);
     (HeckeWeil.Money.refuteLe _ _ q862 :)
   have q864 := HeckeWeil.Money.protectCut _ q863 (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.NormLemma.rr q32) q363 q816
   have q865 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q24) _ _ _ (HeckeWeil.Money.Bridge.right q32) q176 q864
   have q866 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q867 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q868 := HeckeWeil.Money.protectCut _ q720 (HeckeWeil.Money.protectCut _ q815) q277 q851 q865 (HeckeWeil.Money.DB.mulLogP _ _ q816) (HeckeWeil.Money.DB.mulLogP _ _ q351) q214 (HeckeWeil.Money.DB.mulPP _ _ q205 q213)
     (HeckeWeil.Money.DB.mulLogP _ _ q176) (HeckeWeil.Money.DB.mulLogP _ _ q363) q275 (HeckeWeil.Money.DB.rpLog _ _ _ q273 q274) (@HeckeWeil.Money.DB.logPosLe _ q38 (@Real.exp_pos _) q212) q866
     (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q867 (HeckeWeil.Money.DB.powLog q5 40)
     (HeckeWeil.Money.DB.powLog q28 4) HeckeWeil.Money.DB.onePos
   let q870 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q425
   have q875 := fun (q869 : q870 < q36) (q871 : 0 < q32) => have q874 := (fun (q872 : q32 ≤ q373) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q32 q36 (HeckeWeil.Money.Bridge.right q32) _ q373 q870
     (@HeckeWeil.Money.Bridge.dyadic _ q30 q425 (HeckeWeil.Money.Bridge.right q30) 2) q871 q872) q869 :); (HeckeWeil.Money.refuteLe _ _ q874 :)
   have q898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 1) _
     (HeckeWeil.Money.payLeaf 0 209920000 q6)
   have q899 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) _ q898
   let q900 := HeckeWeil.Money.scale 5120000 q10
   let q901 := HeckeWeil.Money.scale 5120000 q13
   let q902 := q901 + HeckeWeil.Money.scale 5120000 q15
   let q903 := q900 + q902
   let q904 := HeckeWeil.Money.scale 71432074464043402250231597592076782948843520000 q16
   let q905 := HeckeWeil.Money.scale 20480000 q431 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q906 := q904 + q905
   let q907 := q903 + q906
   let q908 := HeckeWeil.Money.scale 5120000 q428
   let q909 := HeckeWeil.Money.scale 5120000 q425
   let q910 := HeckeWeil.Money.scale 5120000 q33
   let q911 := HeckeWeil.Money.scale 5120000 q36
   let q912 := q910 + (HeckeWeil.Money.scale 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + q911)
   let q913 := q908 + q909 + q912
   let q914 := HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 q40
   let q915 := HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 q42
   let q916 := q914 + q915
   let q917 := HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q916
   let q918 := q917 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q919 := q913 + q918
   have q920 := HeckeWeil.Money.payLeft _ _ _ q919 _ (HeckeWeil.Money.payLeft _ _ _ q907 _ q899)
   let q921 := HeckeWeil.Money.scale 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 1 + q49
   let q922 := q921 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)))
   let q923 := HeckeWeil.Money.scale 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 1 + HeckeWeil.Money.scale 209920000 q6
   let q924 := q923 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q907 + q919
   have q925 := HeckeWeil.Money.payScale 5120000 41 (q922 + q907 + q919) q924 q6 q920
   have q926 := HeckeWeil.Money.payRight _ _ _ q922 _ (@HeckeWeil.Money.payLeft 5120000 q903 _ q906 q10 (@HeckeWeil.Money.payLeft 5120000 q900 _ q902 q10 (@HeckeWeil.Money.payLeaf 5120000 5120000 q10)))
   have q928 := HeckeWeil.Money.payLeft _ _ _ q918 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q912 q428 (@HeckeWeil.Money.payLeft 5120000 _ q908 q909 q428 (@HeckeWeil.Money.payLeaf 0 5120000 q428)))
   let q929 := HeckeWeil.Money.scale 10240000 q10
   let q930 := q929 + q902
   let q931 := q922 + (q930 + q906)
   have q932 := HeckeWeil.Money.payRight _ _ _ q930 _ (@HeckeWeil.Money.payRight 20480000 q905 _ q904 q431 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q431 (@HeckeWeil.Money.payLeaf 20480000 20480000 q431)))
   let q933 := HeckeWeil.Money.scale 0 q428 + q909
   let q934 := q933 + q912
   let q935 := q934 + q918
   have q936 := HeckeWeil.Money.payLeft _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q932)
   let q937 := HeckeWeil.Money.scale 40960000 q431
   let q938 := q930 + (q904 + (q937 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
   let q939 := q922 + q938 + q935
   have q940 := HeckeWeil.Money.payScale 5120000 4 (q931 + q935) q939 q431 q936
   have q942 := HeckeWeil.Money.payLeaf 4950957081102848209963552029106841826182924902399999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 714320744640434022502315975920767829488230400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q943 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q942)
   have q944 := HeckeWeil.Money.payLeft _ _ _ q935 _ (HeckeWeil.Money.payLeft _ _ _ q938 _ q943)
   let q945 := HeckeWeil.Money.scale 4950957081102848209963552029106841826182924902399999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 1 + q49
   let q946 := q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q938
   let q947 := q946 + q935
   have q948 := HeckeWeil.Money.payScale 71432074464043402250231597592076782948823040000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q947 q939 1 q944
   have q949 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q950 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)) _ q949
   have q951 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q950)
   have q952 := HeckeWeil.Money.payScale 71432074464043402250231597592076782948823040000 1 q947 (q945 + (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q938 + q935)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q935 _ q951)
   have q954 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q955 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q954
   have q956 := HeckeWeil.Money.payRight _ _ _ q934 _ (HeckeWeil.Money.payRight _ _ _ q917 _ q955)
   have q958 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948797440000 (Real.log 1)
   have q959 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q958
   have q960 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q959
   have q961 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q960)
   let q962 := q917 + (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q963 := HeckeWeil.Money.payLeft _ _ _ (q934 + q962) _ q961
   have q967 := HeckeWeil.Money.payLeaf 0 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   have q968 := HeckeWeil.Money.payRight _ _ _ q910 _ (HeckeWeil.Money.payLeft _ _ _ q911 _ q967)
   have q969 := HeckeWeil.Money.payLeft _ _ _ q962 _ (HeckeWeil.Money.payRight _ _ _ q933 _ q968)
   let q970 := q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897620480000 (Real.log 1))) + q938
   have q971 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000 30720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q972 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897620480000 (Real.log 1)) _ q971
   have q973 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q972
   have q974 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q973)
   let q975 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + q911
   let q976 := q933 + (q910 + q975)
   let q977 := q976 + q962
   have q978 := HeckeWeil.Money.payScale 5120000 6 (q970 + q977) (q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307794190000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897620480000 (Real.log 1))) + q938 + q977) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q977 _ q974)
   have q979 := HeckeWeil.Money.payLeaf 142864148928086804500463195184153565897620480000 5120000 (Real.log 1)
   have q980 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307794190000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q979
   have q981 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q980
   have q982 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q981)
   have q983 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q978 (HeckeWeil.Money.payLeft _ _ _ q977 _ q982)
   have q985 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q986 := HeckeWeil.Money.payRight _ _ _ q904 _ (HeckeWeil.Money.payRight _ _ _ q937 _ q985)
   let q987 := q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307794190000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897625600000 (Real.log 1)))
   have q988 := HeckeWeil.Money.payRight _ _ _ q987 _ (HeckeWeil.Money.payRight _ _ _ q930 _ q986)
   have q989 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q990 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q989
   have q991 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q990
   have q992 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payRight _ _ _ q917 _ q991)
   let q993 := q904 + (q937 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q994 := q930 + q993
   let q995 := q987 + q994
   let q996 := q917 + (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q997 := q976 + q996
   let q998 := q995 + q997
   have q999 := HeckeWeil.Money.payScale 20480000 1 (q995 + q977) q998 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q995 _ q992)
   have q1000 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q1001 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1000
   have q1002 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1001
   have q1003 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payRight _ _ _ q917 _ q1002)
   have q1004 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q999 (HeckeWeil.Money.payRight _ _ _ q995 _ q1003)
   have q1006 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307794190000 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1007 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897625600000 (Real.log 1)) _ q1006
   have q1008 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1007
   have q1009 := HeckeWeil.Money.payLeft _ _ _ q994 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q1008)
   have q1010 := HeckeWeil.Money.payScale 20480000 2 q998 (q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897625600000 (Real.log 1))) + q994 + q997) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q997 _ q1009)
   have q1011 := HeckeWeil.Money.payLeaf 142864148928086804500463195184153565897625600000 20480000 (Real.log 1)
   have q1012 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1011
   have q1013 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1012
   have q1014 := HeckeWeil.Money.payLeft _ _ _ q994 _ (HeckeWeil.Money.payRight _ _ _ q945 _ q1013)
   have q1015 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1010 (HeckeWeil.Money.payLeft _ _ _ q997 _ q1014)
   have q1018 := HeckeWeil.Money.payLeft _ _ _ q975 _ (HeckeWeil.Money.payLeaf 0 5120000 q33)
   have q1019 := HeckeWeil.Money.payRight 5120000 (q114 + q975) (q910 + q975) q933 q33 q1018
   let q1020 := q945 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1)))
   let q1021 := q1020 + q994
   have q1022 := HeckeWeil.Money.payRight _ _ _ q1021 _ (HeckeWeil.Money.payLeft _ _ _ q996 _ q1019)
   have q1023 := HeckeWeil.Money.payRight _ _ _ q1021 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q996 _ (@HeckeWeil.Money.payRight 5120000 _ _ q933 _ (@HeckeWeil.Money.payRight 5120000 q975 _ q114 _
     (HeckeWeil.Money.payLeft _ _ _ q911 _ q967))))
   have q1024 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ (HeckeWeil.Money.payLeaf 5120000 5120000 q36)
   have q1025 := HeckeWeil.Money.payRight _ _ _ q933 _ (HeckeWeil.Money.payRight _ _ _ q114 _ q1024)
   have q1026 := HeckeWeil.Money.payRight _ _ _ q1021 _ (HeckeWeil.Money.payLeft _ _ _ q996 _ q1025)
   have q1028 := HeckeWeil.Money.payLeft _ _ _ (q901 + q143) _ (HeckeWeil.Money.payLeaf 5120000 5120000 q10)
   have q1029 := HeckeWeil.Money.payRight _ _ _ q1020 _ (HeckeWeil.Money.payLeft _ _ _ q993 _ q1028)
   let q1030 := HeckeWeil.Money.scale 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 10240000 q36
   let q1031 := q114 + q1030
   let q1032 := q933 + q1031
   let q1033 := q1032 + q996
   have q1034 := HeckeWeil.Money.payRight _ _ _ q901 _ (HeckeWeil.Money.payLeaf 0 5120000 q15)
   have q1035 := HeckeWeil.Money.payLeft _ _ _ q993 _ (HeckeWeil.Money.payRight _ _ _ q929 _ q1034)
   have q1036 := HeckeWeil.Money.payLeft _ _ _ q1033 _ (HeckeWeil.Money.payRight _ _ _ q1020 _ q1035)
   have q1037 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1033 _ q1029) q1036
   have q1038 := HeckeWeil.Money.payLeft _ _ _ q143 _ (HeckeWeil.Money.payLeaf 5120000 5120000 q13)
   have q1039 := HeckeWeil.Money.payLeft _ _ _ q993 _ (HeckeWeil.Money.payRight _ _ _ q900 _ q1038)
   have q1040 := HeckeWeil.Money.payLeft _ _ _ q1033 _ (HeckeWeil.Money.payRight _ _ _ q1020 _ q1039)
   have q1042 := HeckeWeil.Money.payLeaf 0 71432074464043402250231597592076782948823040000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1043 := HeckeWeil.Money.payLeft _ _ _ (q914 + q182) _ q1042
   have q1044 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1043
   let q1045 := HeckeWeil.Money.scale 10240000 q13
   let q1046 := q900 + (q1045 + q143)
   let q1047 := q1020 + (q1046 + q993)
   have q1048 := HeckeWeil.Money.payRight _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1044)
   have q1049 := HeckeWeil.Money.payLeaf 0 71432074464043402250231597592076782948823040000 q42
   have q1050 := HeckeWeil.Money.payRight 71432074464043402250231597592076782948823040000 (q914 + q182) q916 (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) q42 (HeckeWeil.Money.payRight _ _ _ q914 _ q1049)
   have q1051 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1050
   have q1052 := HeckeWeil.Money.payRight _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1051)
   have q1053 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 71432074464043402250231597592076782948823040000 q914 _ q182 q40
     (@HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948823040000 q40))
   have q1054 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1053
   have q1055 := HeckeWeil.Money.payRight _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1054)
   have q1059 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q431)
   have q1060 := HeckeWeil.Money.payRight _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q904 _ q1059)
   let q1061 := HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 q40
   let q1062 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q1061 + q182) + (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q1063 := q1032 + q1062
   have q1064 := HeckeWeil.Money.payLeft _ _ _ q1063 _ (HeckeWeil.Money.payRight _ _ _ q1020 _ q1060)
   have q1065 := HeckeWeil.Money.payRight _ _ _ q1020 _ (@HeckeWeil.Money.payRight 20480000 _ q906 q1046 _ (@HeckeWeil.Money.payRight 20480000 _ q905 q904 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q985)))
   have q1066 := HeckeWeil.Money.payRight _ _ _ q1020 _ (@HeckeWeil.Money.payRight 20480000 q906 _ q1046 q16 (@HeckeWeil.Money.payLeft 20480000 q904 _ q905 q16
     (@HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843520000 20480000 q16)))
   have q1067 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1063 _ q1065) (HeckeWeil.Money.payLeft _ _ _ q1063 _ q1066)
   have q1069 := HeckeWeil.Money.payLeft _ _ _ q1062 _ (@HeckeWeil.Money.payLeft 5120000 _ q933 q1031 q425 (@HeckeWeil.Money.payRight 5120000 _ q909 _ q425 (@HeckeWeil.Money.payLeaf 0 5120000 q425)))
   let q1070 := HeckeWeil.Money.scale 71432074464043402250231597592076782948864000000 q16 + q905
   let q1071 := q1020 + (q1046 + q1070)
   let q1072 := HeckeWeil.Money.scale 0 q425
   have q1073 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeaf 0 5120000 q428)
   have q1074 := HeckeWeil.Money.payLeft _ _ _ q1062 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1073)
   have q1075 := HeckeWeil.Money.payRight _ _ _ q1020 _ (@HeckeWeil.Money.payLeft 5120000 q1046 _ q1070 q15 (@HeckeWeil.Money.payRight 5120000 _ _ q900 q15 (@HeckeWeil.Money.payRight 5120000 q143 _ q1045 q15
     (HeckeWeil.Money.payLeaf 0 5120000 q15))))
   let q1076 := q908 + q1072
   let q1077 := q1076 + q1031
   let q1078 := q1077 + q1062
   have q1079 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1071 _ q1074) (HeckeWeil.Money.payLeft _ _ _ q1078 _ q1075)
   have q1081 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843520000 4950957081102848209963552029106841826182924902399999999999999999999999999999999999999999999999999956222251220905907330003483164069154657165943298117404 1
   have q1082 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q1081)
   let q1083 := q900 + (q1045 + HeckeWeil.Money.scale 5120000 q15) + q1070
   have q1084 := HeckeWeil.Money.payLeft _ _ _ q1078 _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1082)
   let q1085 := HeckeWeil.Money.scale 71432074464043402250231597592076782948843520000 1 + q49
   let q1086 := q1085 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1))) + q1083 + q1078
   have q1087 := HeckeWeil.Money.payScale 714320744640434022502315975920767829488230399999999999999999999999999999999999999999999999999999993683775966080783051508221492435313036670890679284 6931 q1086 (q1020 + q1083 + q1078) 1 q1084
   have q1088 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307835150000 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906792840000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1089 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1)) _ q1088
   have q1090 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1089
   have q1091 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payRight _ _ _ q1085 _ q1090)
   let q1092 := q1085 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14286414892808680450046319518415356589764607999999999999999999999999999999999999999999999999999999873684734059221522629054709724795638638418214627990000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1))) + q1083 + q1078
   have q1093 := HeckeWeil.Money.payScale 714320744640434022502315975920767829488230399999999999999999999999999999999999999999999999999999993683775966080783051508221492435313036670890679284 10000 q1086 q1092 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1078 _ q1091)
   have q1095 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307763470000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1096 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1)) _ q1095
   have q1097 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1096
   have q1098 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payRight _ _ _ q1085 _ q1097)
   let q1099 := q1085 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1))) + q1083 + q1078
   have q1100 := HeckeWeil.Money.payScale 714320744640434022502315975920767829488230399999999999999999999999999999999999999999999999999999993684697439841369211397249480044250827170930776347 10000 q1099 q1092 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1078 _ q1098)
   have q1101 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843520000 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 1
   have q1102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q1101)
   have q1103 := HeckeWeil.Money.payLeft _ _ _ q1078 _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1102)
   let q1104 := HeckeWeil.Money.scale 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222394085054835416807983627264338810731840985157404 1 + q49
   let q1105 := q1104 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 142864148928086804500463195184153565897646080000 (Real.log 1)))
   let q1106 := q1105 + q1083
   have q1107 := HeckeWeil.Money.payScale 714320744640434022502315975920767829488230399999999999999999999999999999999999999999999999999999993684697439841369211397249480044250827170930776347 6932 q1099 (q1106 + q1078) 1 q1103
   have q1109 := HeckeWeil.Money.payRight _ _ _ q1106 _ (@HeckeWeil.Money.payRight 71432074464043402250231597592076782948823040000 _ q1062 q1077 _ (@HeckeWeil.Money.payRight 71432074464043402250231597592076782948823040000 _ _ _ _
     (@HeckeWeil.Money.payLeft 71432074464043402250231597592076782948823040000 _ _ _ _ q954)))
   have q1110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1061 _ q1049)
   have q1111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1110
   have q1112 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1077 _ q1111)
   have q1116 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payLeft 5120000 q903 _ q1070 q13 (@HeckeWeil.Money.payRight 5120000 q902 _ q900 q13 (@HeckeWeil.Money.payLeft 5120000 q901 q1045 _ q13
     (HeckeWeil.Money.payLeaf 5120000 5120000 q13))))
   let q1117 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q1061 + q915) + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q1118 := HeckeWeil.Money.payLeft _ _ _ (q1077 + q1117) _ q1116
   let q1119 := q1105 + (q903 + q1070)
   have q1120 := HeckeWeil.Money.payRight _ _ _ q1119 _ (@HeckeWeil.Money.payLeft 5120000 q1077 _ q1117 q33 (@HeckeWeil.Money.payRight 5120000 q1031 _ q1076 q33 (@HeckeWeil.Money.payLeft 5120000 q114 q910 q1030 q33
     (HeckeWeil.Money.payLeaf 0 5120000 q33))))
   have q1122 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948823040000 q40
   have q1123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q915 _ q1122)
   have q1124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1123
   let q1125 := q1076 + (q910 + q1030)
   have q1126 := HeckeWeil.Money.payRight _ _ _ q1119 _ (HeckeWeil.Money.payRight _ _ _ q1125 _ q1124)
   have q1127 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payRight 71432074464043402250231597592076782948823040000 q1070 _ q903 q16 (@HeckeWeil.Money.payLeft 71432074464043402250231597592076782948823040000 _ _ q905 q16
     (@HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948864000000 71432074464043402250231597592076782948823040000 q16)))
   let q1128 := q1125 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q916 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q1130 := HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948823040000 71432074464043402250231597592076782948823040000 (Real.log 1)
   have q1131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1130
   have q1132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1131
   let q1133 := q903 + (HeckeWeil.Money.scale 142864148928086804500463195184153565897687040000 q16 + q905)
   have q1134 := HeckeWeil.Money.payLeft _ _ _ q1133 _ (HeckeWeil.Money.payRight _ _ _ q1104 _ q1132)
   have q1135 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000 71432074464043402250231597592076782948823040000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)) _ q1135
   have q1137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1136
   have q1138 := HeckeWeil.Money.payLeft _ _ _ q1133 _ (HeckeWeil.Money.payRight _ _ _ q1104 _ q1137)
   let q1139 := q1104 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837831092882294558484465155950722443491855687560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q1133
   have q1140 := HeckeWeil.Money.payScale 71432074464043402250231597592076782948823040000 1 (q1104 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837759660807830515082214924353130366708906864520000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q1133 + q1128) (q1139 + q1128) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q1128 _ q1138)
   have q1141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 71432074464043402250231597592076782948823040000 _ _ q916 _ q1042)
   have q1142 := HeckeWeil.Money.payRight _ _ _ q1139 _ (HeckeWeil.Money.payRight _ _ _ q1125 _ q1141)
   let q1145 := q921 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307658120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)))
   have q1146 := HeckeWeil.Money.payRight _ _ _ q1145 _ (@HeckeWeil.Money.payRight 71432074464043402250231597592076782948843520000 q906 _ q903 q16 (@HeckeWeil.Money.payLeft 71432074464043402250231597592076782948843520000 q904 _ q905 q16
     (@HeckeWeil.Money.payLeaf 71432074464043402250231597592076782948843520000 71432074464043402250231597592076782948843520000 q16)))
   let q1147 := q917 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q1148 := q1125 + q1147
   have q1149 := HeckeWeil.Money.payLeaf 4951671401847488643986054345082762594012413132799999999999999999999999999999999999999999999999999956222322652980371373405733395666746733948892141637404 71432074464043402250231597592076782948843520000 1
   have q1150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307658120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q1149)
   have q1151 := HeckeWeil.Money.payLeft _ _ _ q1148 _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1150)
   have q1152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1148 _ q1146) q1151
   have q1153 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936837831092882294558484465155950722443491855687560000 9143305531397555488029644491785828217451970560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)) _ q1153
   have q1155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1154
   have q1156 := HeckeWeil.Money.payLeft _ _ _ q1133 _ (HeckeWeil.Money.payRight _ _ _ q1104 _ q1155)
   let q1157 := q1139 + q1148
   have q1158 := HeckeWeil.Money.payScale 71432074464043402250231597592076782948843520000 128 q1157 (q1104 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307658120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q1133 + q1148) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q1148 _ q1156)
   have q1159 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1152 (HeckeWeil.Money.payNeg _ _ _ _ q1158)
   have q1160 := HeckeWeil.Money.payScale 209920000 340282366920938463463374607431768211456 (q1145 + q907 + q1148) q1157 q316 q1159
   let q1162 := q923 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307658120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q907
   have q1163 := HeckeWeil.Money.payRight _ _ _ q1162 _ (@HeckeWeil.Money.payLeft 5120000 _ q1125 q1147 q36 (@HeckeWeil.Money.payRight 5120000 q912 _ q1076 q36 (@HeckeWeil.Money.payRight 5120000 _ q1030 q910 q36 q1024)))
   have q1164 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307658120000 10240000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)) _ q1164
   have q1166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1165
   have q1167 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payRight _ _ _ q923 _ q1166)
   let q1168 := q1076 + q912 + q1147
   let q1169 := q923 + (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307668360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1))) + q907
   have q1170 := HeckeWeil.Money.payScale 5120000 2 (q1162 + q1168) (q1169 + q1168) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1168 _ q1167)
   have q1171 := HeckeWeil.Money.payLeft _ _ _ q1147 _ (@HeckeWeil.Money.payLeft 5120000 q1076 _ q912 q425 (@HeckeWeil.Money.payRight 5120000 q1072 q909 q908 q425 (@HeckeWeil.Money.payLeaf 0 5120000 q425)))
   have q1172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1170 (HeckeWeil.Money.payRight _ _ _ q1169 _ q1171)
   have q1174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q990
   have q1175 := HeckeWeil.Money.payRight _ _ _ q913 _ (HeckeWeil.Money.payRight _ _ _ q917 _ q1174)
   let q1176 := q1169 + q919
   have q1177 := HeckeWeil.Money.payScale 5000 4096 q1176 (q1169 + (q913 + q1147)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1169 _ q1175)
   have q1178 := HeckeWeil.Money.payLeaf 7143207446404340225023159759207678294882303999999999999999999999999999999999999999999999999999999936846974398413692113972494800442508271709307668360000 95110000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000 (Real.log 1)) _ q1178
   have q1180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 71432074464043402250231597592076782948823040000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1179
   have q1181 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payRight _ _ _ q923 _ q1180)
   have q1182 := HeckeWeil.Money.payScale 5000 19022 q1176 q924 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q919 _ q1181)
   have q1188 := fun (q876 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q316 ≤ q6) (q877 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q878 : q40 ≤ q16) (q879 : q425 = q429) (q880 : q431 = q432) (q881 : q40 = q434) (q882 : q13 < q33) (q883 : q13 = q10 + q15) (q884 : q33 = Real.log (HeckeWeil.Money.NormLemma.qp 63 0) + q36)
     (q885 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q886 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q887 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q888 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q889 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q890 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q891 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q892 : Real.log 1 = 0) (q893 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q894 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q895 : q428 = q451) (q896 : q10 = HeckeWeil.Money.scale 41 q6) => have q927 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q925 (HeckeWeil.Money.payLeft _ _ _ q919 _ q926) (HeckeWeil.Money.flipEq _ _ q896) :);
     have q941 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q931 _ q928) q940 (HeckeWeil.Money.weakenEq _ _ q895) :); have q953 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q948 q952 (@HeckeWeil.Money.flipEq _ _ q894) :);
     have q957 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q935 _ q951) (HeckeWeil.Money.payRight _ _ _ q946 _ q956) (@HeckeWeil.Money.flipEq _ _ q893) :); have q964 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 71432074464043402250231597592076782948797440000 _) q963 (HeckeWeil.Money.flipEq _ _ q892) :); have q965 := (HeckeWeil.Money.stepLL _ _ _ q953 (HeckeWeil.Money.stepLL _ _ _ q957 q964) :);
     have q966 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q927 q941) q965 :); have q984 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q970 _ q969) q983 (@HeckeWeil.Money.weakenEq _ _ q889) :);
     have q1005 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q977 _ q988) q1004 (@HeckeWeil.Money.weakenEq _ _ q888) :); have q1016 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q995 _ q1003) q1015 (@HeckeWeil.Money.weakenEq _ _ q887) :); have q1017 := (HeckeWeil.Money.stepLL _ _ _ q984 (HeckeWeil.Money.stepLL _ _ _ q1005 q1016) :);
     have q1027 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1022 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1023 q1026) (@HeckeWeil.Money.weakenEq q33 _ q884) :); have q1041 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1037 q1040
     (@HeckeWeil.Money.flipEq q13 _ q883) :); have q1056 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1048 q1052) q1055 (HeckeWeil.Money.flipEq _ _ q881) :); have q1057 := (HeckeWeil.Money.stepLL _ _ _ q1027
     (HeckeWeil.Money.stepLL _ _ _ q1041 q1056) :); have q1058 := (HeckeWeil.Money.stepLL _ _ _ q966 (HeckeWeil.Money.stepLL _ _ _ q1017 q1057) :); have q1068 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1064 q1067
     (HeckeWeil.Money.weakenEq _ _ q880) :); have q1080 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1071 _ q1069) q1079 (HeckeWeil.Money.weakenEq _ _ q879) :);
     have q1094 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1087 q1093 q891 :); have q1108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1100 q1107 q890 :); have q1113 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1109 q1112 q885 :);
     have q1114 := (HeckeWeil.Money.stepTT _ _ _ q1094 (HeckeWeil.Money.stepTL _ _ _ q1108 q1113) :); have q1115 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1068 q1080) q1114 :);
     have q1121 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1118 q1120 q882 :); have q1129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1126 (HeckeWeil.Money.payLeft _ _ _ q1128 _ q1127) q878 :); have q1143 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1128 _ q1134) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1140 q1142) q877 :); have q1144 := (HeckeWeil.Money.stepTT _ _ _ q1121 (HeckeWeil.Money.stepLT _ _ _ q1129 q1143) :);
     have q1161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1160 (@HeckeWeil.Money.payLeft 209920000 _ _ q1148 q6 (@HeckeWeil.Money.payLeft 209920000 q1145 _ q907 q6 (@HeckeWeil.Money.payLeft 209920000 q921 q923 _ q6 q898))) q876 :);
     have q1183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1177 q1182 q886 :); have q1187 := (fun (q897 : q36 ≤ q870) => have q1173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1163 q1172 q897 :); have q1184 := (HeckeWeil.Money.stepLL _ _ _ q1161
     (HeckeWeil.Money.stepLL _ _ _ q1173 q1183) :); have q1185 := (HeckeWeil.Money.stepTT _ _ _ q1115 (HeckeWeil.Money.stepTL _ _ _ q1144 q1184) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1058 q1185) :) :);
     (HeckeWeil.Money.refuteLe _ _ q1187 :)
   have q1189 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q1198 := fun (q1 : ¬q4 ≤ q3 * X u ^ 41) => have q139 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q138 q1) :); have q140 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q123 q139) :);
     have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q112 _ q110) q120 (HeckeWeil.Money.weakenEq _ _ q140) :); have q179 := (HeckeWeil.Money.stepLL _ _ _ q141 (HeckeWeil.Money.stepLL _ _ _ q165 q178) :);
     have q180 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q95 q108) q179 :); have q253 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q250 q252 (@HeckeWeil.Money.DB.logPosLt _ _ q163 q139) :);
     have q1190 := (HeckeWeil.Money.protectCut _ q1188 q352 q302 q277 (HeckeWeil.Money.DB.mulLogP _ _ q816) (HeckeWeil.Money.DB.mulLogP _ _ q351) q214 (@HeckeWeil.Money.DB.logPosLt _ _ q163 q139) (HeckeWeil.Money.DB.mulLogP _ _ q163) q140
     (@HeckeWeil.Money.DB.logPosLe _ q38 (@Real.exp_pos _) q212) q1189 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q867 (HeckeWeil.Money.DB.powLog q28 4) (HeckeWeil.Money.DB.powLog q5 41) :);
     have q1191 := (HeckeWeil.Money.protectCut _ q411 (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.NormLemma.rr q32) q363 (HeckeWeil.Money.protectCut _ q419 q868 q366) (HeckeWeil.Money.protectCut _ q875 q1190 q366) :);
     have q1192 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q32) _ q375 _ (@HeckeWeil.Money.Bridge.dyadic _ q24 q25 (@HeckeWeil.Money.Bridge.right q24) 2) q366 q1191 :);
     have q1193 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q355 _ q354) q362 q1192 :); have q1194 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q320 q352) q1193 :);
     have q1195 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q282 q289 q302) q1194 :); have q1196 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q253 q278) q1195 :);
     have q1197 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q89 q180) (HeckeWeil.Money.stepTT _ _ _ q248 q1196) :); (HeckeWeil.Money.crash _ q1197 :)
   exact Classical.byContradiction q1198)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
