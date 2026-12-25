-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Canvas
public import OAI.NumberTheory.ShaFiniteness.Activation.Primer
public import OAI.NumberTheory.ShaFiniteness.FS.Transport

/-!
# The seed in the activation slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

lemma exposes_raw (x : c.S.State) :
    c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]; exact c.S.good _
  · rw [c.S.cut_rawFlag]; exact c.cut_show ..

lemma exposes_f {α : Type} (r : TapeBits → α) :
    c.S.Exposes c.slot (c.S.raw.f u r) (c.showFlag (c.S.meter.f u r)) := by
  have e : c.S.raw.f u r = c.S.rawFlag (c.S.meter.f u r) := by
    rw [Meter.f, c.S.read_raw]
    exact (c.S.states.embed.toPush.push_dil _ _).symm
  rw [e]; exact c.exposes_raw _

lemma transported_route {x : d.script.Br → F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Transport c.slot x X) (g : d.script.Br → Gate) :
    c.S.Transport c.slot (fun σ => warp (c.S.tape.act (Op.gate (g σ))) (x σ))
      (c.P.route g X) :=
  h.warped (d.script.rat_gates g) (fun _ => c.S.tape.act_gate_bijective _)
    (c.P.gates_bijective g)

lemma slot_sum_le {f : d.script.Br → ℝ} {C : ℝ} (h : ∀ σ, f σ ≤ C) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q * 0.1 * C := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => h σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d.script.card_br,
    ← mul_assoc, div_mul_cancel₀ _ d.script.g_pos.ne']
  change (actSlot c.q).width * _ ≤ _
  rw [actSlot_width]

variable {c} {w : Workshop d (scale c.q)} {J : ArchKit d.arena}
variable {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : Arch.Seed c.S.tape c.S.raw J w c.l y) (h : c.S.Exposes c.slot y Y)
include p h

lemma correlation :
    (actSlot c.q).width ≤ pair (clip Y (-C0) C0) (c.showFlag (c.S.meter.f u c.l.y)) := by
  rw [(h.clip ..).pairwise (c.exposes_f _)]
  exact le_mul_of_one_le_right (actSlot c.q).width_pos.le p.correlation


lemma pulse [PriceTheory] (T : c.Tensor) : c.Pulse Y where
  size_sq := by
    rw [← pair_self, h.pairwise h, pair_self]
    change (actSlot c.q).width * _ ≤ _
    rw [actSlot_width]
    have := size_nonneg y
    have := p.size_Y
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3
     let q2 := scale c.q
     have q3 := @Tape.fullR (ActData.script d) c.S.toSquare (Square.tape c.S.toSquare)
     have q4 := @instFThOfFlagTheory (Tape.Cut (Square.tape c.S.toSquare)) qi2
     let q5 := size y ^ 2
     have q6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (size y))) _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log q5))
     have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q6
     have q8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
     let q9 := q5 * q2
     let q10 := HeckeWeil.Money.scale 20480000 (Real.log q9)
     let q11 := Real.log q2
     let q12 := HeckeWeil.Money.NormLemma.qp 0 9 * q9
     let q13 := Real.log q12
     let q14 := q10 + (HeckeWeil.Money.scale 20480000 q11 + HeckeWeil.Money.scale 20480000 q13)
     let q15 := q14 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q16 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (size y))
     have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q5)) _ q16
     have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q17
     have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q18
     let q20 := HeckeWeil.Money.scale 0 (Real.log q5) + HeckeWeil.Money.scale 81920000 (Real.log (size y))
     let q21 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q20
     let q22 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21
     have q23 := HeckeWeil.Money.payScale 20480000 2 (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000
       (Real.log 1) + (HeckeWeil.Money.scale 0 (Real.log q5) + HeckeWeil.Money.scale 40960000 (Real.log (size y)))) + q15) (q22 + q15) (Real.log (size y)) (HeckeWeil.Money.payLeft _ _ _ q15 _ q19)
     have q24 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (size y) 2)
     have q25 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q8) q23 q24
     have q26 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
     have q27 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q26
     have q28 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q27) (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
     have q29 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
     have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q29
     have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q20)) _
       (HeckeWeil.Money.payRight _ _ _ q14 _ q30)
     have q32 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
     have q33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q32
     have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q33
     have q35 := HeckeWeil.Money.payRight _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q34)
     have q36 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q22 _ _ q27) (HeckeWeil.Money.payNeg _ _ _ _ q35)
     have q37 := HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q36 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 9))
     let q38 := q14 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q39 := HeckeWeil.Money.payLeaf 187669720000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q39
     have q41 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q40)
     let q42 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21
     have q43 := HeckeWeil.Money.payScale 20480000 1 (q42 + q38) (q22 + q38) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q41
     have q44 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q44
     have q46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q45
     have q47 := HeckeWeil.Money.payRight _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q46)
     have q48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q32
     have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q48
     have q50 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q49)
     have q51 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q43 q47) q50 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9 1 1 4 rfl))
     have q52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q11) _ (HeckeWeil.Money.payLeaf 0 20480000 q13)
     have q53 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q10 _ q52)
     let q54 := HeckeWeil.Money.scale 0 q13
     have q55 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log q9)
     have q56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q11 + q54) _ q55
     have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q56
     have q58 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ q42 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ q29))) (HeckeWeil.Money.payRight _ _ _ q42 _ q57)
     have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q60 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
     have q61 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q62 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q63 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q64 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q62 q63
     have q65 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q61 q64)
     have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q65) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q67 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q66
     have q68 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q60 (HeckeWeil.Money.NormLemma.tr _ _ _ q67 q68)
     have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q69
     have q71 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q70
     have q72 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
     have q73 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (size y)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ q73 (HeckeWeil.Money.NormLemma.rpnat (size y) 1)
     have q75 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (size y) 2) q74
     have q76 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q71 q72) q75
     have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ q76 (@HeckeWeil.Money.NormLemma.tr _ _ q12 (@HeckeWeil.Money.NormLemma.tiass _ q2 q5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q9 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm q2 q5)))
     have q78 := HeckeWeil.Money.Translate.r_le _ _ _ _ q77 (HeckeWeil.Money.NormLemma.rr q2)
     have q85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (size y))) _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log q5))
     have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q85
     have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q86
     have q88 := HeckeWeil.Money.payLeft _ _ _ (q10 + (HeckeWeil.Money.scale 20480000 q11 + q54) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q87
     have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 20480000 _ _ q10 q11 (@HeckeWeil.Money.payLeft 20480000 _ _ q54 q11 (@HeckeWeil.Money.payLeaf 20480000 20480000 q11)))
     let q90 := HeckeWeil.Money.scale 20480000 (Real.log 1) + (HeckeWeil.Money.scale 20480000 (Real.log q5) + HeckeWeil.Money.scale 81920000 (Real.log (size y)))
     let q91 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90
     have q92 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 (HeckeWeil.Money.payRight _ _ _ q91 _ q89)
     have q97 := fun (q93 : 0 < q12) => have q96 := (fun (q94 : q9 ≤ 0) => have q95 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 9 q9) q94 :); (HeckeWeil.Money.absurdLe _ _ q95 q93 :) :);
       (HeckeWeil.Money.refuteLe _ _ q96 :)
     let q100 := q10 + (HeckeWeil.Money.scale 40960000 q11 + q54)
     let q101 := q100 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 130059688244 1)
     have q103 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q102)
     let q104 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90 + q101
     have q105 := HeckeWeil.Money.payScale 18764924 6931 q104 (q91 + q101) 1 q103
     have q106 := HeckeWeil.Money.payLeaf 187669720000 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q106
     have q108 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q107)
     let q109 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 375318960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90 + q101
     have q110 := HeckeWeil.Money.payScale 18764924 10000 q104 q109 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q108
     have q111 := HeckeWeil.Money.payLt _ _ _ _ _ _ q105 q110 HeckeWeil.Money.LogConst.lower
     have q112 := HeckeWeil.Money.payLeaf 187696790000 187622170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q112
     have q114 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q113)
     let q115 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 187696790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90 + q101
     have q116 := HeckeWeil.Money.payScale 18762217 10000 q115 q109 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q114
     let q117 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187696790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90 + q101
     have q118 := HeckeWeil.Money.payScale 18762217 6932 q115 q117 1 (@HeckeWeil.Money.payLeft 130059688244 _ _ q101 _ (@HeckeWeil.Money.payLeft 130059688244 _ _ q90 _ (@HeckeWeil.Money.payLeft 130059688244 _ _ _ _
       (HeckeWeil.Money.payLeaf 0 130059688244 1))))
     have q119 := HeckeWeil.Money.payLt _ _ _ _ _ _ q116 q118 HeckeWeil.Money.LogConst.upper
     have q121 := HeckeWeil.Money.payLeaf 187649240000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q121
     have q123 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q122)
     let q124 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q90
     let q125 := q124 + q101
     have q126 := HeckeWeil.Money.payScale 5000 9510 q125 q117 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q123
     have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q44
     have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q127
     have q129 := HeckeWeil.Money.payRight _ _ _ q124 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q128)
     have q130 := HeckeWeil.Money.payScale 5000 4096 q125 (q124 + (q100 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q129
     have q131 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 20480000 _ _ q10 q11 (@HeckeWeil.Money.payLeft 20480000 _ _ q54 q11 (@HeckeWeil.Money.payLeaf 20480000 20480000 q11)))
     have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log q5)) _ q16
     have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q135
     have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q136
     have q138 := HeckeWeil.Money.payLeaf 187649240000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q138
     have q140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1) + (HeckeWeil.Money.scale 20480000 (Real.log q5) + HeckeWeil.Money.scale 40960000 (Real.log (size y)))) _ q139
     have q146 := fun (q141 : 0 < q5) (q142 : 0 ≤ size y) => have q145 := (fun (q143 : size y ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q142 q143) q141 :); (HeckeWeil.Money.refuteLe _ _ q145 :)
     have q152 := fun (q147 : 0 < q9) (q148 : 0 ≤ q2) => have q151 := (fun (q149 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q149 q148) q147 :); (HeckeWeil.Money.refuteLe _ _ q151 :)
     have q154 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (size y)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q159 := fun (q1 : (¬q2 * 0.1 * size y ^ 2 ≤ q2 :)) => have q79 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q78 q1) :); have q80 := (HeckeWeil.Money.stepTL _ _ _ (scale_pos c.q)
       (HeckeWeil.Money.relax _ _ q79) :); have q81 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q80) :); have q82 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q42 _ q53) q58 q81 :);
       have q83 := (HeckeWeil.Money.stepLL _ _ _ q37 (HeckeWeil.Money.stepLL _ _ _ q51 q82) :); have q84 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q25 q28) q83 :); have q98 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.protectCut _ q97 q80) :); have q99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q42 _ q57) q92 (HeckeWeil.Money.weakenEq _ _ q98) :); have q120 := (HeckeWeil.Money.stepLT _ _ _ q99
       (HeckeWeil.Money.stepTT _ _ _ q111 q119) :); have q133 := (HeckeWeil.Money.DB.logPosLt _ _ (scale_pos c.q) q79 :); have q134 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q124 _ q132)
       (@HeckeWeil.Money.payRight 20480000 _ q15 q124 q13 (@HeckeWeil.Money.payLeft 20480000 _ q14 _ q13 (HeckeWeil.Money.payRight _ _ _ q10 _ q52))) q133 :); have q153 := (HeckeWeil.Money.protectCut _ q152
       (HeckeWeil.Money.protectCut _ q97 q80) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q155 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q146 q153 qi3) (HeckeWeil.Money.Translate.yes _ _ q154 this) :);
       have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q137) (HeckeWeil.Money.payLeft _ _ _ q15 _ q140) q155 :); have q157 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q126 q130 q131) (HeckeWeil.Money.stepTL _ _ _ q134 q156) :); have q158 := (HeckeWeil.Money.stepLT _ _ _ q84 (HeckeWeil.Money.stepTT _ _ _ q120 q157) :); (HeckeWeil.Money.crash _ q158 :)
     exact Classical.byContradiction q159)
  fixed g hg := by
    have e (σ) : warp (c.S.tape.act (Op.gate (g σ))) y = y :=
      warp_eq fun t => (p.recipe_Y t).stable_gate (c.S.calibrated T.tensor)
        (hg σ) (Finset.disjoint_coe.mpr c.l.disj)
    have hh := c.transported_route h g
    simp only [e] at hh
    exact hh.unique h
  ortho hx := by
    refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_) (.ch hx)
    rw [h.shows]
    exact uncolored_recipe T c.l.disj (p.recipe_Y t)
  absorb v a := by
    have k := h.cadd (c.exposes_f (c.tag v ∘ c.l.mark))
    let g (σ) := c.l.shift (a σ ∘ c.tag v)
    refine ((c.transported_route k g).dist_sq_eq k).trans_le ?_
    refine (c.slot_sum_le (C := (Arch.fog u)^2) (fun σ => ?_)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1 qi2 _
                                                                          let q2 := scale c.q
                                                                          let q4 := Real.log (Nat.cast (r u))
                                                                          let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                                          let q6 := q5 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                          let q8 := q6⁻¹
                                                                          let q9 := q8 ^ 2
                                                                          let q10 := q9 * q2
                                                                          let q11 := Real.log q10
                                                                          let q12 := Real.log q9
                                                                          let q13 := Real.log q2
                                                                          let q15 := HeckeWeil.Money.NormLemma.qp 0 9 * q10
                                                                          let q16 := Real.log q15
                                                                          let q25 := q5 ^ HeckeWeil.Money.NormLemma.qp 0 4
                                                                          let q26 := q25⁻¹
                                                                          let q27 := q26 * q2
                                                                          let q29 := Real.log q8
                                                                          let q31 := Real.log q6
                                                                          let q34 := Real.log q26
                                                                          let q35 := Real.log q25
                                                                          let q37 := Real.log q5
                                                                          let q38 := HeckeWeil.Money.scale 4096000 q37
                                                                          let q39 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q38
                                                                          let q40 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39
                                                                          let q41 := Real.log q27
                                                                          let q42 := HeckeWeil.Money.scale 20480000 q41
                                                                          let q43 := q42 + HeckeWeil.Money.scale 20480000 q13
                                                                          have q44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q34) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q35)
                                                                          have q45 := HeckeWeil.Money.payRight _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q44)
                                                                          let q46 := HeckeWeil.Money.scale 40960000 q29
                                                                          let q47 := HeckeWeil.Money.scale 20480000 q11
                                                                          let q48 := HeckeWeil.Money.scale 20480000 q12 + q47
                                                                          let q49 := HeckeWeil.Money.scale 40960000 q31 + q46 + q48
                                                                          let q50 := HeckeWeil.Money.scale 20480000 q16
                                                                          let q51 := q50 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                                                                          let q52 := q49 + q51
                                                                          have q53 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q45)
                                                                          have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q35) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q34)
                                                                          have q55 := HeckeWeil.Money.payRight _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q54)
                                                                          have q57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q31) _ (HeckeWeil.Money.payLeaf 0 40960000 q29)
                                                                          have q58 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q57)
                                                                          let q59 := HeckeWeil.Money.scale 40960000 q34
                                                                          let q60 := HeckeWeil.Money.scale 40960000 q35 + q59
                                                                          let q61 := q60 + q43
                                                                          let q62 := q40 + q61
                                                                          have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 0 40960000 q31)
                                                                          have q64 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q63)
                                                                          have q65 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q62 _ q64)
                                                                          let q67 := HeckeWeil.Money.scale 0 q31
                                                                          have q68 := HeckeWeil.Money.payRight _ _ _ (q67 + HeckeWeil.Money.scale 0 q29) _ (@HeckeWeil.Money.payLeft 20480000 _ _ q47 q12
                                                                            (@HeckeWeil.Money.payLeaf 0 20480000 q12))
                                                                          have q69 := HeckeWeil.Money.payRight _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q68)
                                                                          let q70 := HeckeWeil.Money.scale 0 q12 + q47
                                                                          have q71 := HeckeWeil.Money.payLeft _ _ _ q70 _ (@HeckeWeil.Money.payRight 40960000 _ q46 q67 q29 (HeckeWeil.Money.payLeaf 0 40960000 q29))
                                                                          have q72 := HeckeWeil.Money.payRight _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q71)
                                                                          let q73 := q67 + q46
                                                                          let q74 := q73 + q70
                                                                          let q75 := q74 + q51
                                                                          have q76 := HeckeWeil.Money.payScale 20480000 2 (q62 + (q67 + HeckeWeil.Money.scale 0 q29 + q70 + q51)) (q62 + q75) q29 q72
                                                                          have q79 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
                                                                          have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q79
                                                                          have q81 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q80)
                                                                          have q83 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                          have q84 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0))) _ (HeckeWeil.Money.payRight _ _ _ q50 _ q83)
                                                                          have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q38) + q61) _ (HeckeWeil.Money.payRight _ _ _ q74 _ q84)
                                                                          have q86 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                                                                          have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q86
                                                                          let q88 := q50 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                          have q89 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q88 _ q87)
                                                                          have q90 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q62 _ q89)
                                                                          have q91 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q62 _ _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q80)) q90
                                                                          have q93 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                          have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q93
                                                                          have q95 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q88 _ q94)
                                                                          let q96 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39
                                                                          let q97 := q96 + q61
                                                                          let q98 := q74 + (q88 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                          have q99 := HeckeWeil.Money.payScale 20480000 1 (q97 + (q74 + (q88 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0
                                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) (q97 + q98) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q97 _ q95)
                                                                          have q100 := HeckeWeil.Money.payLeaf 471563480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                          have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q100
                                                                          have q102 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q101)
                                                                          have q103 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q99 (HeckeWeil.Money.payLeft _ _ _ q98 _ q102)
                                                                          have q104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q86
                                                                          have q105 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q88 _ q104)
                                                                          have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 20480000 q16)
                                                                          have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0))) _ q107
                                                                          have q109 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q108)
                                                                          have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ q83
                                                                          have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0))) _ q110
                                                                          have q112 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q111)
                                                                          let q113 := HeckeWeil.Money.scale 0 q16 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                          let q114 := q113 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0)))
                                                                          have q115 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payRight 20480000 q70 _ q73 q11 (@HeckeWeil.Money.payRight 20480000 q47 _ _ q11
                                                                            (@HeckeWeil.Money.payLeaf 20480000 20480000 q11)))
                                                                          have q116 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 (HeckeWeil.Money.payRight _ _ _ q97 _ q115)
                                                                          have q119 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q47 q12 (@HeckeWeil.Money.payLeaf 0 20480000 q12))
                                                                          have q120 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q119)
                                                                          have q121 := HeckeWeil.Money.payRight _ _ _ q96 _ (@HeckeWeil.Money.payRight 20480000 q43 _ q60 q13 (@HeckeWeil.Money.payRight 20480000 _ _ q42 q13
                                                                            (@HeckeWeil.Money.payLeaf 20480000 20480000 q13)))
                                                                          let q122 := q73 + q48 + q114
                                                                          have q123 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q120 (HeckeWeil.Money.payLeft _ _ _ q122 _ q121)
                                                                          let q125 := q42 + HeckeWeil.Money.scale 40960000 q13
                                                                          have q126 := HeckeWeil.Money.payLeft _ _ _ q125 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q59 q35 (HeckeWeil.Money.payLeaf 20480000 20480000 q35))
                                                                          have q127 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q96 _ q126)
                                                                          let q128 := HeckeWeil.Money.scale 20480000 q35
                                                                          let q129 := q128 + q59 + q125
                                                                          let q130 := q96 + q129
                                                                          let q131 := q130 + q122
                                                                          have q132 := HeckeWeil.Money.payScale 4096000 5 q131 (q96 + (q60 + q125) + q122) q35 q127
                                                                          have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q37)
                                                                          have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q133
                                                                          have q135 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q134)
                                                                          have q136 := HeckeWeil.Money.payScale 4096000 1 q131 (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 8192000 q37) + q129 + q122) q37 q135
                                                                          have q138 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payLeft 40960000 _ q49 q114 q31 (@HeckeWeil.Money.payLeft 40960000 q73 _ q48 q31
                                                                            (@HeckeWeil.Money.payLeft 40960000 q67 _ q46 q31 (HeckeWeil.Money.payLeaf 0 40960000 q31))))
                                                                          let q139 := q49 + q114
                                                                          have q140 := HeckeWeil.Money.payScale 4096000 10 q131 (q130 + q139) q31 q138
                                                                          have q142 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 20480000 _ _ q96 q34 (@HeckeWeil.Money.payLeft 20480000 _ _ q43 q34
                                                                            (@HeckeWeil.Money.payRight 20480000 _ q59 q128 q34 (HeckeWeil.Money.payLeaf 20480000 20480000 q34))))
                                                                          have q143 := HeckeWeil.Money.payRight _ _ _ (q128 + q59) _ (@HeckeWeil.Money.payRight 20480000 _ _ q42 q13 (@HeckeWeil.Money.payLeaf 20480000 20480000 q13))
                                                                          have q144 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payRight _ _ _ q96 _ q143)
                                                                          let q145 := q128 + HeckeWeil.Money.scale 20480000 q34
                                                                          have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q13) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q41)
                                                                          have q147 := HeckeWeil.Money.payRight _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q145 _ q146)
                                                                          have q154 := fun (q148 : 0 < q6) (q149 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q150 : 0 ≤ q5) => have q153 := (fun (q151 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                            (HeckeWeil.Money.DB.rpZeroPos _ _ q149 q150 q151) q148 :); (HeckeWeil.Money.refuteLe _ _ q153 :)
                                                                          let q160 := q145 + (HeckeWeil.Money.scale 40960000 q41 + HeckeWeil.Money.scale 20480000 q13)
                                                                          have q161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                            (HeckeWeil.Money.payLeaf 0 326854842676 1)
                                                                          have q162 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q161)
                                                                          let q163 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39 + q160 + q139
                                                                          have q164 := HeckeWeil.Money.payScale 47158396 6931 q163 (q96 + q160 + q139) 1 (HeckeWeil.Money.payLeft _ _ _ q139 _ q162)
                                                                          have q165 := HeckeWeil.Money.payLeaf 471563480000 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                          have q166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q165
                                                                          have q167 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q166)
                                                                          let q168 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 943147440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39 + q160 + q139
                                                                          have q169 := HeckeWeil.Money.payScale 47158396 10000 q163 q168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q139 _ q167)
                                                                          have q170 := HeckeWeil.Money.payLeaf 471631510000 471515930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                          have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q170
                                                                          have q172 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q171)
                                                                          let q173 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39 + q160 + q139
                                                                          have q174 := HeckeWeil.Money.payScale 47151593 10000 q173 q168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q139 _ q172)
                                                                          have q175 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                            (HeckeWeil.Money.payLeaf 0 326854842676 1)
                                                                          have q176 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q175)
                                                                          let q177 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39 + q160 + q139
                                                                          have q178 := HeckeWeil.Money.payScale 47151593 6932 q173 q177 1 (HeckeWeil.Money.payLeft _ _ _ q139 _ q176)
                                                                          have q180 := HeckeWeil.Money.payLeaf 471583960000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                          have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q180
                                                                          have q182 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q181)
                                                                          let q183 := q40 + q160
                                                                          let q184 := q183 + q139
                                                                          have q185 := HeckeWeil.Money.payScale 5000 9510 q184 q177 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q139 _ q182)
                                                                          have q186 := HeckeWeil.Money.payRight _ _ _ q183 _ (@HeckeWeil.Money.payRight 20480000 q114 _ q49 _ (@HeckeWeil.Money.payRight 20480000 _ _ q113 _
                                                                            (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q93)))
                                                                          let q187 := q49 + (q113 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                          have q188 := HeckeWeil.Money.payScale 5000 4096 q184 (q183 + q187) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q186
                                                                          have q189 := HeckeWeil.Money.payRight _ _ _ (q40 + (q145 + q43)) _ (@HeckeWeil.Money.payRight 20480000 _ q51 q49 q16 (@HeckeWeil.Money.payLeft 20480000 q113 _ _ q16
                                                                            (@HeckeWeil.Money.payLeft 20480000 _ q50 _ q16 (HeckeWeil.Money.payLeaf 0 20480000 q16))))
                                                                          have q196 := fun (q3 : 0 < q6) (q7 : q11 = q12 + q13) (q14 : q16 = Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q11) (q17 : HeckeWeil.Money.scale 9510 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q18 : Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                            (q19 : Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q20 : HeckeWeil.Money.scale 10000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q21 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) (q22 : Real.log 1 = 0) (q23 : 0 < q2) (q24 : q27 < q15) (q28 : q12 = HeckeWeil.Money.scale 2 q29) (q30 : q29 = -q31)
                                                                            (q32 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q33 : q34 = -q35) => have q56 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q53 (HeckeWeil.Money.payLeft _ _ _ q52 _ q55)
                                                                            (@HeckeWeil.Money.flipEq q34 _ q33) :); have q66 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q62 _ q58) q65
                                                                            (@HeckeWeil.Money.weakenEq q29 _ q30) :); have q77 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q76 (@HeckeWeil.Money.weakenEq q12 _ q28) :);
                                                                            have q78 := (HeckeWeil.Money.stepLL _ _ _ q56 (HeckeWeil.Money.stepLL _ _ _ q66 q77) :); have q82 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q81
                                                                            (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ q22) :); have q92 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q85 q91
                                                                            (@HeckeWeil.Money.weakenEq _ _ q19) :); have q106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q103 (HeckeWeil.Money.payRight _ _ _ q97 _ q105)
                                                                            (@HeckeWeil.Money.flipEq _ _ q18) :); have q117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q116 (@HeckeWeil.Money.weakenEq q16 _ q14) :);
                                                                            have q118 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q82 q92) (HeckeWeil.Money.stepLL _ _ _ q106 q117) :);
                                                                            have q124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q97 _ q115) q123 (@HeckeWeil.Money.weakenEq q11 _ q7) :);
                                                                            have q179 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q164 q169 q21) (HeckeWeil.Money.payLt _ _ _ _ _ _ q174 q178 q20) :); have q195 := (fun
                                                                            (q36 : 0 ≤ q5) => have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q132 q136 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q5 0 4 q36)) :);
                                                                            have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q140 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q5 0 9 q36)) :);
                                                                            have q155 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 4) (HeckeWeil.Money.protectCut _ q154 q3 q32 q36) :);
                                                                            have q156 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q25) q155 :); have q157 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                            (HeckeWeil.Money.DB.mulPP _ _ q156 q23) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q144)
                                                                            (HeckeWeil.Money.payLeft _ _ _ q139 _ q147) (HeckeWeil.Money.flipEq _ _ q157) :); have q159 := (HeckeWeil.Money.stepLL _ _ _
                                                                            (HeckeWeil.Money.stepLL _ _ _ q124 q137) (HeckeWeil.Money.stepLL _ _ _ q141 q158) :); have q190 := (HeckeWeil.Money.DB.logPosLt _ _
                                                                            (HeckeWeil.Money.DB.mulPP _ _ q156 q23) q24 :); have q191 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q183 q187 q41
                                                                            (@HeckeWeil.Money.payRight 20480000 _ q160 q40 q41 (HeckeWeil.Money.payRight _ _ _ q145 _ q146))) q189 q190 :); have q192 := (HeckeWeil.Money.stepLT _ _ _
                                                                            (HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q188 q17) q191 :); have q193 := (HeckeWeil.Money.stepLT _ _ _ q159 (HeckeWeil.Money.stepTT _ _ _ q179 q192) :);
                                                                            have q194 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q78 q118) q193 :); (HeckeWeil.Money.crash _ q194 :) :);
                                                                            (HeckeWeil.Money.refuteLe _ _ q195 :)
                                                                          have q201 := fun (q197 : 0 < q8) => have q200 := (fun (q198 : q6 ≤ 0) => have q199 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q6) q198 :);
                                                                            (HeckeWeil.Money.absurdLe _ _ q199 q197 :) :); (HeckeWeil.Money.refuteLe _ _ q200 :)
                                                                          have q207 := fun (q202 : 0 < q9) (q203 : 0 ≤ q8) => have q206 := (fun (q204 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                            (HeckeWeil.Money.DB.powZero _ 1 q203 q204) q202 :); (HeckeWeil.Money.refuteLe _ _ q206 :)
                                                                          have q213 := fun (q208 : 0 < q10) (q209 : 0 ≤ q2) => have q212 := (fun (q210 : q9 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                            (HeckeWeil.Money.DB.mulBN _ _ q210 q209) q208 :); (HeckeWeil.Money.refuteLe _ _ q212 :)
                                                                          have q218 := fun (q214 : 0 < q15) => have q217 := (fun (q215 : q10 ≤ 0) => have q216 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 9 q10) q215 :);
                                                                            (HeckeWeil.Money.absurdLe _ _ q216 q214 :) :); (HeckeWeil.Money.refuteLe _ _ q217 :)
                                                                          let q220 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t
                                                                          let q222 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
                                                                          let q225 := HeckeWeil.Money.scale 1 q5
                                                                          let q227 := HeckeWeil.Money.scale 100 q220 + HeckeWeil.Money.scale 100 q222
                                                                          let q228 := HeckeWeil.Money.scale 0 q4 + q225 + q227
                                                                          have q229 := HeckeWeil.Money.payScale 1 100 q228 (HeckeWeil.Money.scale 100 q4 + q225 + q227) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4
                                                                            (@HeckeWeil.Money.payLeft 100 _ _ q225 q4 (@HeckeWeil.Money.payLeaf 0 100 q4)))
                                                                          have q230 := HeckeWeil.Money.payScale 1 1 q228 (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5 + q227) q5 (@HeckeWeil.Money.payLeft 1 _ _ q227 q5
                                                                            (@HeckeWeil.Money.payRight 1 q225 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                                          have q232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q222) _ (HeckeWeil.Money.payLeaf 0 100 q220)
                                                                          have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5) _ q232
                                                                          have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q220) _ (HeckeWeil.Money.payLeaf 100 100 q222)
                                                                          have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5) _ q234
                                                                          have q238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q4) _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                                          have q239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q220 + HeckeWeil.Money.scale 100 q222) _ q238
                                                                          have q240 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q4 + q225 + (HeckeWeil.Money.scale 0 q220 + HeckeWeil.Money.scale 100 q222))
                                                                          have q244 := fun (q219 : 0 < q220) (q221 : q222 ≤ q4) (q223 : q222 = q220) (q224 : q225 = HeckeWeil.Money.scale 100 q4) =>
                                                                            have q231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 q230 (HeckeWeil.Money.flipEq _ _ q224) :); have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 q235
                                                                            (HeckeWeil.Money.flipEq _ _ q223) :); have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q235 (@HeckeWeil.Money.payLeft 100 _ _ _ q4
                                                                            (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q221 :); have q243 := (fun (q226 : q5 < 0) =>
                                                                            have q241 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q239 q240 q226) (@HeckeWeil.Money.payLt 99 _ _ _ _ q220
                                                                            (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q227 _ q220 q232) q219) :); have q242 := (HeckeWeil.Money.stepLT _ _ _
                                                                            (HeckeWeil.Money.stepLL _ _ _ q231 q236) (HeckeWeil.Money.stepLT _ _ _ q237 q241) :); (HeckeWeil.Money.crash _ q242 :) :); (HeckeWeil.Money.refuteLt _ _ q243 :)
                                                                          have q253 := fun (q245 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q246 : HeckeWeil.Money.scale 10000
                                                                            (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q248 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                            (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                            (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q245 :);
                                                                            have q249 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                            (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) q246 :); have q252 := (fun (q247 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                            have q250 := (HeckeWeil.Money.stepTL _ _ _ q249 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                            (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q247) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q248 q250) :) :);
                                                                            (HeckeWeil.Money.refuteLe _ _ q252 :)
                                                                          have q254 := HeckeWeil.Money.protectCut _ q253 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                          have q255 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                          have q256 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                            (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                          have q257 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q256
                                                                          have q258 := HeckeWeil.Money.NormLemma.tr _ _ _ q257 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                          have q259 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q258
                                                                          have q260 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q259) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                                          have q261 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q260 (t_big u))
                                                                          have q262 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                          have q263 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                                          have q264 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q263
                                                                          have q265 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q264
                                                                          have q266 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q265
                                                                          have q267 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q266 (r_eq u))
                                                                          have q268 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                          have q269 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                          have q270 := HeckeWeil.Money.protectCut _ q244 (HeckeWeil.Money.DB.mulPP _ _ q254 q261) (HeckeWeil.Money.DB.logPosLe _ _ q262 q267)
                                                                            (HeckeWeil.Money.DB.rpLog _ _ _ q268 q269) (HeckeWeil.Money.DB.mulScale 99 0 q4)
                                                                          have q271 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 4) q270
                                                                          have q272 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q25) q271
                                                                          have q273 := HeckeWeil.Money.DB.mulNN _ _ q272 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                                                                          have q274 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
                                                                          have q275 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                          have q276 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                          have q277 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                          have q278 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q276 q277
                                                                          have q279 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q275 q278)
                                                                          have q280 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q279) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                          have q281 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q280
                                                                          have q282 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                          have q283 := HeckeWeil.Money.NormLemma.tr _ _ _ q274 (HeckeWeil.Money.NormLemma.tr _ _ _ q281 q282)
                                                                          have q284 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q283
                                                                          have q285 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q284
                                                                          have q286 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                          have q287 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
                                                                          have q288 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                          have q289 := HeckeWeil.Money.NormLemma.ticomm q4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                                          have q290 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                                                          have q291 := HeckeWeil.Money.NormLemma.tr _ _ _ q290 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                          have q292 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q291
                                                                          have q293 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q292 q282)
                                                                          have q294 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q288 q289) q293
                                                                          have q295 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q294)
                                                                          have q296 := HeckeWeil.Money.NormLemma.tr _ _ _ q295 (HeckeWeil.Money.NormLemma.ti1' q8)
                                                                          have q297 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 10)))) _ q287 q296
                                                                          have q298 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q297 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                          have q299 := HeckeWeil.Money.NormLemma.tr _ _ _ q298 (HeckeWeil.Money.NormLemma.rpnat q8 1)
                                                                          have q300 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))) (Nat.cast 2)) _
                                                                            (HeckeWeil.Money.Translate.rpowN (Arch.fog u) 2) q299
                                                                          have q301 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q285 q286) q300
                                                                          have q302 := HeckeWeil.Money.NormLemma.tr _ _ _ q301 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.tiass _ q2 q9)
                                                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q10 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q2 q9)))
                                                                          have q303 := HeckeWeil.Money.Translate.rdiv (Nat.cast 2) ((10 ^ 1 : ℝ) :)
                                                                          have q304 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q280
                                                                          have q305 := HeckeWeil.Money.NormLemma.tr _ _ _ q304 (HeckeWeil.Money.NormLemma.qp_mul 1 0 0 9 0 4 rfl)
                                                                          have q306 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 2 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q303 q305)
                                                                          have q307 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q288 q289) q306
                                                                          have q308 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q307)
                                                                          have q309 := HeckeWeil.Money.NormLemma.tr _ _ _ q308 (HeckeWeil.Money.NormLemma.ticomm q2 q26)
                                                                          have q310 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.2)
                                                                          have q311 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) 0.2))) _ q310 q309
                                                                          have q315 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 9) q270
                                                                          have q316 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q6) q315
                                                                          have q319 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                                                                          have q321 := fun (q1 : (@Not (@LE.le ℝ _ (q2 * 0.1 * Arch.fog u ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.2))) :)) =>
                                                                            have q312 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q302 q311) q1 :); have q313 := (HeckeWeil.Money.stepLT _ _ _ q273
                                                                            (HeckeWeil.Money.refuteLe _ _ q312) :); have q314 := (HeckeWeil.Money.protectCut _ q213 (HeckeWeil.Money.protectCut _ q218 q313) (HeckeWeil.Money.relax _ _
                                                                            (scale_pos c.q)) :); have q317 := (HeckeWeil.Money.protectCut _ q201 (HeckeWeil.Money.protectCut _ q207 q314 q316) :); have q318 := (HeckeWeil.Money.DB.mulLogP _ _
                                                                            (HeckeWeil.Money.protectCut _ q218 q313) :); have q320 := (HeckeWeil.Money.protectCut _ q196 q317 q318 (HeckeWeil.Money.DB.mulLogP _ _ q313) q319
                                                                            (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl) (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one
                                                                            (scale_pos c.q) (HeckeWeil.Money.refuteLe _ _ q312) (HeckeWeil.Money.DB.powLog q8 2) (Real.log_inv q6) (HeckeWeil.Money.NormLemma.qp_pos 0 9) (Real.log_inv q25) :);
                                                                            (HeckeWeil.Money.badPair _ _ q320 q270 :)
                                                                          exact Classical.byContradiction q321))
    rw [← (c.S.calibrated T.tensor).act]
    exact pow_le_pow_left₀ dist_nonneg
      (p.absorb (c.tag v) (c.balanced v) (a σ)) _

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
