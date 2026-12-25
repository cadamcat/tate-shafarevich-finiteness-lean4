-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Display
public import OAI.NumberTheory.ShaFiniteness.Activation.Pad
import OAI.NumberTheory.ShaFiniteness.FS.Exact

/-!
# Transferring the prepared flags; paying for the floored flag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable [TapeTheory] [FlagTheory.{1}]

namespace FS.Exposes

variable {D : Script} {S : FS D} {s : S.menu}
    {x : F S.tape.Cut} {X : F (S.slot s).obj.Cut}

lemma simple (h : S.Exposes s x X) (k : Simple x) : Simple X := by
  unfold Simple
  rw [show cut X = _ from funext h.shows]
  exact (k.image (S.view s)).subset (by rintro _ ⟨r,rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩)

lemma cap (h : S.Exposes s x X) {a b : ℝ} (hab : a ≤ b) (k : InCap a b x) : InCap a b X := by
  have e : X = OAI.NumberTheory.HeckeWeil.AR.clip X a b :=
    h.unique (by have g := h.clip a b; rw [k.clip_eq] at g; exact g)
  rw [e]
  exact inCap_clip X hab


end FS.Exposes

namespace Activation.Scene

variable {E : Geo} {u : Param} {d : ActData E u} {c : Scene d}

lemma balance_view {x} (hx : c.S.Fine x) :
    c.critical.balance (c.S.view c.slot x) ≤ c.critical.mass + c.S.tape.ht x := by
  have h := c.S.valid_nil.price hx c.slot
  rw [c.S.tape.deg_nil, mul_neg] at h
  change -((actSlot c.q).nu * _) ≤ c.critical.price _ at h
  rw [WC.Bundle.balance, sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le.mp h).trans
    (mul_le_of_le_one_left hx.small.ht_nonneg ((actSlot_nu_bounds c.q).2.trans (by norm_num))))

lemma tally_balance {x : F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Exposes c.slot x X)
    (k : Simple x) (b : InCap (-C0) C0 x) (hx : ∀ r, c.S.Fine (cut x r)) :
    tally c.critical.balance X (-C0) C0 ≤ (C0 - -C0) * c.critical.mass +
      spread c.S.tape.ht x := by
  rw [k.spread_eq c.S.tape.ht_bot b, c.S.tape.ht_top, mul_zero, zero_add,
    ← tally_const x _ (by (set_option backward.isDefEq.respectTransparency false in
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
                           have q12 := HeckeWeil.Money.Translate.r_le (-C0) C0 _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q11) q11
                           have q16 := fun (q1 : ¬-C0 ≤ C0) => have q13 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); have q14 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ q2)
                             (HeckeWeil.Money.relax _ _ q13) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q14 :)
                           exact Classical.byContradiction q16))]
  unfold tally
  rw [← integral_add (k.integrableOn fun _ => c.critical.mass) (k.integrableOn _)]
  refine integral_mono ((h.simple k).integrableOn _) (k.integrableOn fun x => c.critical.mass + c.S.tape.ht x) ?_
  intro r
  dsimp only
  rw [h.shows]
  exact balance_view (hx r)


lemma exposes_offset (c : Scene d) (w : Workshop d (scale c.q)) (N : ℕ) [NeZero N] :
    c.S.Exposes c.slot (w.offset c.S.tape N) (c.offset w N) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [Workshop.offset, Tape.cut_offset, ← Obj.Hom.map_top]
    exact c.S.good_top.map (Op.rat_blocks ..)
  · rw [c.cut_offset, Workshop.offset, Tape.cut_offset, ← Obj.Hom.map_top,
      ← Obj.Hom.map_top, c.S.tie.view_map _ c.S.good_top (Op.rat_blocks ..), c.S.view_top]


set_option maxHeartbeats 4000000 in
lemma mount [PriceTheory] {w : Workshop d (scale c.q)} {J : ArchKit d.arena}
    {N : ℕ} [NeZero N] {y z : F c.S.tape.Cut}
    (p : Arch.Prepared c.S.tape c.S.raw J w c.l N y z)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (ends : ∀ Y, c.S.Exposes c.slot (clip y (-C0) C0) Y → c.AtEnds w J Y)
    (path : ∀ X, c.S.Exposes c.slot p.padOffset X → c.AtPaths w J X) :
    ∃ Y Z, c.Primer w J N Y Z := by
  obtain ⟨Y,h⟩ := FS.exists_exposes c.slot (fun r => (p.recipe_Y r).fine.good)
  obtain ⟨I,dI,g⟩ := p.recipe_padded
  obtain ⟨Z,k⟩ := FS.exists_exposes c.slot (fun r => (g r).fine.good)
  refine ⟨Y,Z, pulse p.toSeed h T, correlation p.toSeed h, ends _ (h.clip ..), ?_,
    k.simple p.simple_padded, k.cap (by (set_option backward.isDefEq.respectTransparency false in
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
                                         have q12 := HeckeWeil.Money.Translate.r_le (-C0) C0 _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q11) q11
                                         have q16 := fun (q1 : ¬-C0 ≤ C0) => have q13 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); have q14 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.relax _ _ q2)
                                           (HeckeWeil.Money.relax _ _ q13) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.negGt _ q2) q14 :)
                                         exact Classical.byContradiction q16)) p.cap_padded, ?_, ?_, ⟨I,dI,?_⟩, ?_,
    path _ (k.cadd (c.exposes_offset w N))⟩
  · rw [k.dist_sq_eq (h.clip ..)]
    exact (c.slot_sum_le (fun _ => pow_le_pow_left₀ dist_nonneg p.close_padded 2)).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2 _ _
           let q2 := scale c.q
           let q3 := Real.log (Nat.cast (r u))
           let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
           have q11 := fun (q7 : q4 ≤ 0) => have q10 := (fun (q8 : 0 < q3) => have q9 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q3) q8 :); (HeckeWeil.Money.absurdLt _ _ q9 q7 :) :);
             (HeckeWeil.Money.refuteLt _ _ q10 :)
           have q14 := fun (q5 : 0 < q3) => have q13 := (fun (q6 : q4 ≤ 0) => HeckeWeil.Money.badPair _ _ q5 (HeckeWeil.Money.protectCut _ q11 q6) :); (HeckeWeil.Money.refuteLe _ _ q13 :)
           let q15 : ℝ := Nat.cast u.t
           let q16 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q15
           have q17 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q23 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
           have q27 := fun (q18 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q19 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q21 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q18 :);
             have q22 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
             (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q19 :); have q26 := (fun (q20 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
             have q24 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q23 q20 :);
             have q25 := (HeckeWeil.Money.stepTT _ _ _ q21 (HeckeWeil.Money.stepTT _ _ _ q22 q24) :); (HeckeWeil.Money.crash _ q25 :) :); (HeckeWeil.Money.refuteLt _ _ q26 :)
           have q28 := HeckeWeil.Money.protectCut _ q27 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q29 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q17 2) HeckeWeil.Money.DB.onePos q28
           have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
           have q32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q31
           have q33 := HeckeWeil.Money.NormLemma.tr _ _ _ q32 (@HeckeWeil.Money.NormLemma.ti1' _)
           have q34 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q33
           have q35 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q34) (HeckeWeil.Money.NormLemma.rr q15)
           have q36 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q35 (t_big u))
           let q38 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q15)
           have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q38) _ (HeckeWeil.Money.payLeaf 0 1 q16)
           have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q41
           have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payLeaf 1 1 q38)
           have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q43
           have q49 := fun (q37 : q38 = q16) (q39 : q38 ≤ q3) => have q45 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q44 (HeckeWeil.Money.flipEq _ _ q37) :); have q48 := (fun (q40 : q3 < q16) => have q46 := (HeckeWeil.Money.stepLT _ _ _
             (@HeckeWeil.Money.payLe 1 _ _ _ q38 q3 q44 (@HeckeWeil.Money.payLeft 1 _ _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)) q39) (@HeckeWeil.Money.payLt 0 _ _ _ q3 q16 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
             (@HeckeWeil.Money.payLeaf 1 1 q3)) q42 q40) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q45 q46) :) :); (HeckeWeil.Money.refuteLt _ _ q48 :)
           have q50 := HeckeWeil.Money.NormLemma.ticomm q15 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q51 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q52 := HeckeWeil.Money.DB.rpPos _ q15 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q53 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q15)
           have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q53
           have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q54
           have q56 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q55
           have q57 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q56 (r_eq u))
           have q58 := HeckeWeil.Money.protectCut _ q49 (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) (HeckeWeil.Money.DB.logPosLe _ _ q52 q57)
           have q59 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q16) _ _ _ (HeckeWeil.Money.Bridge.right q3) (HeckeWeil.Money.DB.mulPP _ _ q29 q36) q58
           have q60 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q4) (HeckeWeil.Money.protectCut _ q14 q59)
           let q62 := HeckeWeil.Money.scale 1 q4
           let q63 := HeckeWeil.Money.scale 100 q3
           let q65 := q4⁻¹
           let q66 := q4 ^ HeckeWeil.Money.NormLemma.qp 0 9
           let q67 := q66⁻¹
           let q68 := q65 + q67
           let q69 := HeckeWeil.Money.scale 2 q68
           let q71 := Real.log q65
           let q72 := Real.log q68
           let q73 := q67 * q2
           let q74 := Real.log q73
           let q75 := q68 ^ 2
           let q76 := q75 * q2
           let q77 := HeckeWeil.Money.NormLemma.qp 0 9 * q76
           let q78 := Real.log q77
           let q79 := Real.log q67
           let q80 := Real.log q2
           let q81 := Real.log q66
           let q82 := Real.log q4
           let q83 := Real.log q76
           let q84 := Real.log q75
           let q85 := q84 + q80
           let q86 := Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q83
           let q87 := HeckeWeil.Money.scale 2 q72
           let q88 := -q82
           let q89 := -q81
           let q90 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q79
           let q92 := HeckeWeil.Money.scale 2 q67
           let q93 := HeckeWeil.Money.scale 2 q65
           let q102 := Real.log q15
           let q121 := HeckeWeil.Money.scale 2560000 q74
           let q122 := q121 + (HeckeWeil.Money.scale 2560000 q80 + HeckeWeil.Money.scale 5120000 q71)
           have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 q79) _ (HeckeWeil.Money.payLeaf 2560000 2560000 q81)
           have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q123
           let q125 := Real.log q3
           let q126 := HeckeWeil.Money.scale 5120000 q82
           let q127 := HeckeWeil.Money.scale 9728000 (Real.log 1) + (HeckeWeil.Money.scale 4864000 q125 + q126)
           let q128 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127
           have q129 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q124)
           let q130 := HeckeWeil.Money.scale 2560000 q84
           let q131 := HeckeWeil.Money.scale 2560000 q83
           let q132 := HeckeWeil.Money.scale 5120000 q72 + q131
           let q133 := HeckeWeil.Money.scale 2560000 q78
           let q134 := q133 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           let q135 := HeckeWeil.Money.scale 4864000 (Real.log q16)
           let q136 := HeckeWeil.Money.scale 4864000 q102 + HeckeWeil.Money.scale 4864000 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           let q137 := q135 + q136 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q138 := q130 + q132 + q134 + q137
           have q139 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q138 _ q129)
           have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5120000 q81) _ (HeckeWeil.Money.payLeaf 2560000 2560000 q79)
           have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q140
           have q142 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q141)
           let q144 := HeckeWeil.Money.scale 5120000 q79
           let q145 := HeckeWeil.Money.scale 5120000 q81 + q144
           let q146 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145
           have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 q80) _ (HeckeWeil.Money.payLeaf 0 5120000 q71)
           have q148 := HeckeWeil.Money.payRight _ _ _ q146 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q147)
           have q149 := HeckeWeil.Money.payLeft _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q148)
           have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 q125) _ (HeckeWeil.Money.payLeaf 0 5120000 q82)
           have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log 1)) _ q150
           have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q151
           let q153 := HeckeWeil.Money.scale 0 q71
           let q154 := HeckeWeil.Money.scale 2560000 q80 + q153
           let q155 := q121 + q154
           let q156 := q146 + q155
           have q157 := HeckeWeil.Money.payLeft _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q152)
           have q159 := HeckeWeil.Money.payLeft _ _ _ q137 _ (@HeckeWeil.Money.payLeft 2560000 _ _ q134 q84 (@HeckeWeil.Money.payLeft 2560000 _ q130 q132 q84 (@HeckeWeil.Money.payLeaf 0 2560000 q84)))
           let q160 := HeckeWeil.Money.scale 0 q82
           let q161 := HeckeWeil.Money.scale 4864000 q125 + q160
           let q162 := HeckeWeil.Money.scale 9728000 (Real.log 1) + q161
           let q163 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156
           let q164 := HeckeWeil.Money.scale 0 q84
           have q165 := HeckeWeil.Money.payRight _ _ _ q164 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q131 q72 (@HeckeWeil.Money.payLeaf 5120000 5120000 q72))
           have q166 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q165)
           let q167 := HeckeWeil.Money.scale 10240000 q72 + q131
           let q168 := q164 + q167
           let q169 := q168 + q134
           let q170 := q169 + q137
           let q171 := q163 + q170
           have q172 := HeckeWeil.Money.payScale 2560000 2 (q163 + (q164 + q132 + q134 + q137)) q171 q72 (HeckeWeil.Money.payRight _ _ _ q163 _ q166)
           have q175 := HeckeWeil.Money.payLeaf 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q175
           have q177 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q176)
           let q178 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156
           let q179 := q178 + q170
           have q180 := HeckeWeil.Money.payScale 4864000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q179 q171 1 (HeckeWeil.Money.payLeft _ _ _ q170 _ q177)
           have q181 := HeckeWeil.Money.payLeaf 4864000 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q181
           have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q182
           have q184 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q183)
           have q185 := HeckeWeil.Money.payScale 4864000 1 q179 (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 9728000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q162 + q156 + q170) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (HeckeWeil.Money.payLeft _ _ _ q170 _ q184)
           have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 q136 _ q135 _ (@HeckeWeil.Money.payRight 4864000 _ _ _ _
             (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           have q188 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q169 _ q187)
           have q190 := HeckeWeil.Money.payLeaf 9728000 7168000 (Real.log 1)
           have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q190)
           let q192 := q135 + (HeckeWeil.Money.scale 4864000 q102 + HeckeWeil.Money.scale 9728000 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
           let q193 := q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q194 := HeckeWeil.Money.payLeft _ _ _ (q169 + q193) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q191)
           have q197 := HeckeWeil.Money.payLeaf 0 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q197
           have q199 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q198)
           have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 16896000 (Real.log 1) + q161) + q156) _ (HeckeWeil.Money.payLeft _ _ _ q193 _ q199)
           have q201 := HeckeWeil.Money.payLeaf 16896000 2560000 (Real.log 1)
           have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q201)
           let q203 := q168 + (q133 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q204 := HeckeWeil.Money.payLeft _ _ _ (q203 + q193) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q202)
           have q205 := HeckeWeil.Money.payLeaf 0 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
           have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
           have q207 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q206)
           let q208 := HeckeWeil.Money.scale 19456000 (Real.log 1) + q161
           have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180038888000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q208 + q156) _ q207
           have q210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 (HeckeWeil.Money.payNeg _ _ _ _ q209)
           have q212 := HeckeWeil.Money.payLeaf 9728000 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q212
           have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q213
           have q215 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q214)
           let q216 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q208
           let q217 := q216 + q156
           let q218 := q203 + (q192 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           have q219 := HeckeWeil.Money.payScale 2560000 1 (q217 + (q203 + (q192 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 9728000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q217 + q218) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q217 _ q215)
           have q220 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q220
           have q222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q221
           have q223 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q222)
           have q224 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 (HeckeWeil.Money.payLeft _ _ _ q218 _ q223)
           have q225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
           have q226 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q225)
           have q228 := HeckeWeil.Money.payLeaf 0 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q228
           have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q229
           have q231 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q230)
           let q232 := q203 + (q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           have q233 := HeckeWeil.Money.payScale 4864000 2 (q217 + q232) (q217 + (q203 + (q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 9728000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q217 _ q231)
           have q234 := HeckeWeil.Money.payLeaf 0 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q234
           have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q235
           have q237 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q236)
           have q238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q233 (HeckeWeil.Money.payRight _ _ _ q217 _ q237)
           have q239 := HeckeWeil.Money.payRight _ _ _ q216 _ (@HeckeWeil.Money.payLeft 4864000 q146 _ q155 _ (@HeckeWeil.Money.payLeft 4864000 _ _ q145 _ (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           let q242 := HeckeWeil.Money.scale 14592000 (Real.log 1) + q161
           have q243 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q243
           have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q244
           let q246 := HeckeWeil.Money.scale 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145
           let q247 := q246 + q155
           have q248 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q245)
           let q249 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q242
           let q250 := q249 + q247
           have q251 := HeckeWeil.Money.payScale 4864000 2 (q250 + q232)
             (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q242 + q247 + q232) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q232 _ q248)
           have q252 := HeckeWeil.Money.payLeaf 14592000 4864000 (Real.log 1)
           have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180036328000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q252)
           have q254 := HeckeWeil.Money.payLeft _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q247 _ q253)
           have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q234
           have q256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q255
           have q257 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q256)
           let q259 := q192 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
             (HeckeWeil.Money.payLeaf 0 2560000 q78)
           have q261 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q260)
           let q262 := HeckeWeil.Money.scale 0 q78
           have q263 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q262 _ q198)
           have q264 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q263)
           let q265 := q262 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q266 := HeckeWeil.Money.payLeft _ _ _ q265 _ (@HeckeWeil.Money.payRight 2560000 q167 _ q164 q83 (@HeckeWeil.Money.payRight 2560000 q131 _ _ q83 (@HeckeWeil.Money.payLeaf 2560000 2560000 q83)))
           have q267 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q266)
           have q269 := HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payLeft 2560000 q168 _ q265 q84 (@HeckeWeil.Money.payLeft 2560000 q164 q130 q167 q84 (@HeckeWeil.Money.payLeaf 0 2560000 q84)))
           have q270 := HeckeWeil.Money.payRight _ _ _ q246 _ (@HeckeWeil.Money.payRight 2560000 q154 _ q121 q80 (@HeckeWeil.Money.payLeft 2560000 _ _ q153 q80 (@HeckeWeil.Money.payLeaf 2560000 2560000 q80)))
           let q271 := q130 + q167
           let q272 := q271 + q265
           let q273 := q272 + q259
           have q274 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q270)
           have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q269) q274
           let q279 := HeckeWeil.Money.scale 0 q125
           have q280 := HeckeWeil.Money.payLeaf 4864000 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q281 := q121 + (HeckeWeil.Money.scale 5120000 q80 + q153)
           have q282 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q280)
           have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + q160))) _ q282
           have q284 := HeckeWeil.Money.payLeft _ _ _ q160 _ (HeckeWeil.Money.payLeaf 0 4864000 q125)
           have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ q284
           have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q285
           have q287 := HeckeWeil.Money.payLeft _ _ _ (q246 + q281) _ q286
           have q288 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q283) (HeckeWeil.Money.payLeft _ _ _ q273 _ q287)
           have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 4864000 q160 _ q279 q82 (@HeckeWeil.Money.payLeaf 0 4864000 q82))
           have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q289
           let q291 := q146 + q281
           have q292 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q290)
           have q297 := fun (q293 : 0 < q65) => have q296 := (fun (q294 : q4 ≤ 0) => have q295 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q4) q294 :); (HeckeWeil.Money.absurdLe _ _ q295 q293 :) :);
             (HeckeWeil.Money.refuteLe _ _ q296 :)
           let q300 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + HeckeWeil.Money.scale 4864000 q82))
           have q301 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payLeft 2560000 _ q146 q281 q81 (@HeckeWeil.Money.payRight 2560000 _ q145 _ q81 (@HeckeWeil.Money.payLeft 2560000 _ _ q144 q81
             (HeckeWeil.Money.payLeaf 2560000 2560000 q81))))
           let q302 := HeckeWeil.Money.scale 2560000 q81
           let q303 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q302 + q144)
           let q304 := q303 + q281
           let q305 := q300 + q304 + q273
           have q306 := HeckeWeil.Money.payScale 256000 10 q305 (q300 + q291 + q273) q81 (HeckeWeil.Money.payLeft _ _ _ q273 _ q301)
           have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 256000 _ q126 q279 q82 (@HeckeWeil.Money.payLeaf 4864000 256000 q82))
           have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q307
           have q309 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q308)
           let q310 := HeckeWeil.Money.scale 14592000 (Real.log 1) + (q279 + q126)
           let q311 := HeckeWeil.Money.scale 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310
           have q312 := HeckeWeil.Money.payScale 256000 1 q305 (q311 + q304 + q273) q82 q309
           have q314 := HeckeWeil.Money.payRight _ _ _ q311 _ (@HeckeWeil.Money.payLeft 2560000 _ q303 q155 q79 (@HeckeWeil.Money.payRight 2560000 _ _ _ q79 (@HeckeWeil.Money.payRight 2560000 _ q144 q302 q79
             (HeckeWeil.Money.payLeaf 2560000 2560000 q79))))
           have q315 := HeckeWeil.Money.payRight _ _ _ q303 _ (@HeckeWeil.Money.payRight 2560000 q154 _ q121 q80 (@HeckeWeil.Money.payLeft 2560000 _ _ q153 q80 (@HeckeWeil.Money.payLeaf 2560000 2560000 q80)))
           have q316 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q311 _ q315)
           have q317 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q314) q316
           let q318 := HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q302 + HeckeWeil.Money.scale 2560000 q79)
           have q319 := HeckeWeil.Money.payRight _ _ _ q318 _ (@HeckeWeil.Money.payLeft 2560000 q121 _ q154 q74 (@HeckeWeil.Money.payLeaf 2560000 2560000 q74))
           have q320 := HeckeWeil.Money.payLeft _ _ _ q273 _ (HeckeWeil.Money.payRight _ _ _ q311 _ q319)
           have q326 := HeckeWeil.Money.payLeaf 0 4864000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q326
           have q328 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payRight _ _ _ q262 _ q327)
           let q329 := HeckeWeil.Money.scale 0 q102 + HeckeWeil.Money.scale 9728000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q330 := HeckeWeil.Money.payLeft _ _ _ (q135 + q329 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q328
           let q331 := q318 + (HeckeWeil.Money.scale 5120000 q74 + q154)
           let q332 := q311 + q331
           have q333 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000
             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 q329 _ q135 q102 (@HeckeWeil.Money.payLeft 4864000 _ _ _ q102 (@HeckeWeil.Money.payLeaf 0 4864000 q102)))
           have q334 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q333)
           have q335 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q332 _ q330) q334
           let q336 := q271 + (q262 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000
             (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 4864000 q135 _ q329 _ (@HeckeWeil.Money.payLeaf 4864000 4864000 _))
           have q338 := HeckeWeil.Money.payRight _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q337)
           have q341 := HeckeWeil.Money.payLeaf 0 337123840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1
           have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q341
           have q343 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q342)
           let q344 := HeckeWeil.Money.scale 9728000 (Real.log q16)
           let q345 := q344 + q329
           let q346 := q336 + (q345 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)))))
           let q347 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q348 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002404 6931 q347 (q332 + q346) 1 (HeckeWeil.Money.payLeft _ _ _ q346 _ q343)
           have q349 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180026600000 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q349
           have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q350
           have q352 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q351)
           let q353 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 972800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360050640000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q354 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018002404 10000 q347 q353 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             (HeckeWeil.Money.payLeft _ _ _ q346 _ q352)
           have q355 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179998070000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q355
           have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q356
           have q358 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q357)
           let q359 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q360 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017999807 10000 q359 q353 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
             (HeckeWeil.Money.payLeft _ _ _ q346 _ q358)
           have q361 := HeckeWeil.Money.payLeaf 0 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1
           have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q361
           have q363 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q362)
           let q364 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180052570000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310 + q331 + q346
           have q365 := HeckeWeil.Money.payScale 48640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017999807 6932 q359 q364 1 (HeckeWeil.Money.payLeft _ _ _ q346 _ q363)
           have q368 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000 28530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q368
           have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q369
           have q371 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q370)
           let q372 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q310
           let q373 := q372 + q331
           let q374 := q373 + q346
           have q375 := HeckeWeil.Money.payScale 3000 9510 q374 q364 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q346 _ q371)
           have q376 := HeckeWeil.Money.payLeaf 0 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q376
           have q378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q377
           have q379 := HeckeWeil.Money.payRight _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q345 _ q378)
           have q380 := HeckeWeil.Money.payScale 3000 4096 q374 (q373 + (q336 + (q345 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q373 _ q379)
           have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 _ q329 q344 _ (@HeckeWeil.Money.payRight 4864000 _ _ _ _
             (@HeckeWeil.Money.payLeaf 4864000 4864000 _)))
           have q382 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q381)
           have q383 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4864000 _ q136 q344 q102 (@HeckeWeil.Money.payLeft 4864000 _ _ _ q102
             (@HeckeWeil.Money.payLeaf 0 4864000 q102)))
           have q384 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q336 _ q383)
           let q385 := q318 + q155
           let q386 := q372 + q385
           let q387 := q344 + q136 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
             (HeckeWeil.Money.payLeaf 0 2560000 q78)
           have q389 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q388)
           let q394 := q271 + (q133 + (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2560000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 12288000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4864000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 4864000 q135 q344 q136 _ (@HeckeWeil.Money.payLeaf 4864000 4864000 _))
           have q396 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q395)
           have q397 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 4864000 q125)
           have q398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14592000 (Real.log 1)) _ q397
           have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q398
           let q400 := q394 + q137
           have q401 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q399)
           have q403 := HeckeWeil.Money.payLeaf 9728000 4864000 (Real.log 1)
           have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4864000 q125 + q126) _ q403
           have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q404
           have q406 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q405)
           have q407 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000 9728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q407
           have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q408
           have q410 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q409)
           let q411 := HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180033768000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127 + q385
           have q412 := HeckeWeil.Money.payScale 4864000 2 (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1 + (HeckeWeil.Money.scale 4864000
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180024040000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q127 + q385 + q400) (q411 + q400) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q400 _ q410)
           have q413 := HeckeWeil.Money.payRight _ _ _ q411 _ (@HeckeWeil.Money.payLeft 4864000 q394 _ q137 _ (@HeckeWeil.Money.payRight 4864000 _ q134 q271 _ (@HeckeWeil.Money.payRight 4864000 _ _ q133 _ q327)))
           have q415 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payLeft 5120000 _ _ q131 q72 (@HeckeWeil.Money.payLeaf 5120000 5120000 q72))
           have q416 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q415)
           have q417 := HeckeWeil.Money.payLeaf 486400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180033768000 5120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q418 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4864000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q417
           have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 337172480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124774662124 1) _ q418
           have q420 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q419)
           have q421 := HeckeWeil.Money.payScale 5120000 1 (q411 + q138) (q128 + q385 + q138) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q138 _ q420)
           have q422 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q421 (@HeckeWeil.Money.payLeft 5120000 _ _ q138 q71 (@HeckeWeil.Money.payRight 5120000 q385 _ q128 q71 (@HeckeWeil.Money.payRight 5120000 q155 q122 q318 q71
             (HeckeWeil.Money.payRight _ _ _ q121 _ q147))))
           have q428 := fun (q423 : q90 < q72) (q424 : 0 < q68) => have q427 := (fun (q425 : q68 ≤ q92) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q68 q72 (HeckeWeil.Money.Bridge.right q68) _ q92 q90
             (@HeckeWeil.Money.Bridge.dyadic _ q67 q79 (@HeckeWeil.Money.Bridge.right q67) 1) q424 q425) q423 :); (HeckeWeil.Money.refuteLe _ _ q427 :)
           have q439 := fun (q61 : q62 = q63 → q38 = q16 → 0 < q4 → q3 ≤ q38 → 0 < q16) (q64 : q68 = q68 → 0 < q65 → 0 < q67 → q65 ≤ q69) (q70 : q71 ≤ HeckeWeil.Money.scale 1 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q72 → q74 < q78 → q74 = q79 + q80 → HeckeWeil.Money.scale 10 q81 = HeckeWeil.Money.scale 1 q82 → q83 = q85 → q78 = q86 → HeckeWeil.Money.scale 9510 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → q84 = q87 → q71 = q88 → q79 = q89 → q90 < q72) (q91 : q68 = q68 → q92 < q68 → q68 ≤ q93) (q94 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q95 : q16 ≤ q3) (q96 : 0 < q68) (q97 : q83 = q85) (q98 : q78 = q86) (q99 : q3 ≤ q38) (q100 : q38 = q16) (q101 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q102) (q103 : HeckeWeil.Money.scale 9510 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q104 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q105 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
             (q106 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q107 : Real.log
             (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q108 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
             (q109 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q110 : Real.log 1 = 0) (q111 : 0 < q2) (q112 : q73 < q77) (q113 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q114 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q115 : q84 = q87) (q116 : q68 = q68) (q117 : q71 = q88) (q118 : q79 = q89) (q119 : q62 = q63) => have q143 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 (HeckeWeil.Money.payLeft _ _ _ q138 _ q142)
             (HeckeWeil.Money.flipEq _ _ q118) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q149 (HeckeWeil.Money.payNeg _ _ _ _ q157) (HeckeWeil.Money.weakenEq _ _ q117) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payRight _ _ _ q163 _ q159) q172 (HeckeWeil.Money.weakenEq _ _ q115) :); have q174 := (HeckeWeil.Money.stepLL _ _ _ q143 (HeckeWeil.Money.stepLL _ _ _ q158 q173) :);
             have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q185 (@HeckeWeil.Money.flipEq _ _ q114) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q184) q188
             (@HeckeWeil.Money.flipEq _ _ q113) :); have q195 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 7168000 _) q194 (HeckeWeil.Money.flipEq _ _ q110) :); have q196 := (HeckeWeil.Money.stepLL _ _ _ q186
             (HeckeWeil.Money.stepLL _ _ _ q189 q195) :); have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q210 (@HeckeWeil.Money.weakenEq _ _ q107) :); have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224
             (HeckeWeil.Money.payRight _ _ _ q217 _ q226) (@HeckeWeil.Money.flipEq _ _ q106) :); have q240 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q238 (HeckeWeil.Money.payLeft _ _ _ q232 _ q239) (@HeckeWeil.Money.flipEq _ _ q105) :);
             have q241 := (HeckeWeil.Money.stepLL _ _ _ q211 (HeckeWeil.Money.stepLL _ _ _ q227 q240) :); have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q254)
             (HeckeWeil.Money.payRight _ _ _ q250 _ q257) (@HeckeWeil.Money.flipEq _ _ q104) :); have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q250 _ q261) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q264 q267)
             (HeckeWeil.Money.weakenEq _ _ q98) :); have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q267 q275 (HeckeWeil.Money.weakenEq _ _ q97) :); have q277 := (HeckeWeil.Money.stepLL _ _ _ q258
             (HeckeWeil.Money.stepLL _ _ _ q268 q276) :); have q278 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q174 q196) (HeckeWeil.Money.stepLL _ _ _ q241 q277) :); have q366 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q348 q354 q109) (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q365 q108) :); have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q406 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q412 q413) q94 :);
             have q438 := (fun (q120 : 0 < q65) => have q298 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q297 q120) :); have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q288 q292 (HeckeWeil.Money.flipEq _ _ q298) :);
             have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q312 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q4 0 9 (@HeckeWeil.Money.relax _ q4 (HeckeWeil.Money.protectCut _ q297 q120)))) :);
             have q321 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q297 q120) :); have q322 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q66) q321 :);
             have q323 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q322 q111) :); have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q320 (HeckeWeil.Money.flipEq _ _ q323) :);
             have q325 := (HeckeWeil.Money.stepLL _ _ _ q299 (HeckeWeil.Money.stepLL _ _ _ q313 q324) :); have q339 := (q61 q119 q100 (HeckeWeil.Money.protectCut _ q297 q120) q99 :); have q340 := (HeckeWeil.Money.flipEq _ _
             (HeckeWeil.Money.DB.mulLogP _ _ q339) :); have q367 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q335 q338 q340) q366 :); have q390 := (HeckeWeil.Money.DB.logPosLt _ _
             (HeckeWeil.Money.DB.mulPP _ _ q322 q111) q112 :); have q391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2560000 _ q373 _ q74 (@HeckeWeil.Money.payRight 2560000 _ q331 q372 q74 q319))
             (HeckeWeil.Money.payRight _ _ _ q386 _ q389) q390 :); have q392 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q384 q101) q391 :); have q393 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q380 q103) q392 :); have q402 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q396 q401 (@HeckeWeil.Money.Bridge.cmpLe _ q16 _ (HeckeWeil.Money.Bridge.right q16) _ q3 q125
             (HeckeWeil.Money.Bridge.right q3) q339 q95) :); have q429 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q65) _ q69 _ (@HeckeWeil.Money.Bridge.dyadic _ q68 q72 (HeckeWeil.Money.Bridge.right q68) 1) q120
             (q64 q116 q120 q322) :); have q430 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q297 q120) :); have q431 := (q70 q429 q390 q323
             (HeckeWeil.Money.DB.rpQ _ 0 9 q430) q97 q98 q103 q106 q107 q108 q109 q110 q115 q117 q118 :); have q432 := (q91 q116 (HeckeWeil.Money.protectCut _ q428 q431 q96) :); have q433 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
             (HeckeWeil.Money.Bridge.right q68) _ q93 _ (@HeckeWeil.Money.Bridge.dyadic _ q65 q71 (@HeckeWeil.Money.Bridge.right q65) 1) q96 q432 :); have q434 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payRight _ _ _ q411 _ q416) q422 q433 :); have q435 := (HeckeWeil.Money.stepLL _ _ _ q402 (HeckeWeil.Money.stepLL _ _ _ q414 q434) :); have q436 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.stepLT _ _ _ q325 q367) (HeckeWeil.Money.stepTL _ _ _ q393 q435) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q278 q436) :) :); (HeckeWeil.Money.refuteLt _ _ q438 :)
           let q445 := HeckeWeil.Money.scale 0 q4
           let q446 := HeckeWeil.Money.scale 100 q16 + HeckeWeil.Money.scale 100 q38
           let q447 := q63 + q445 + q446
           have q448 := HeckeWeil.Money.payScale 1 1 q447 (q63 + q62 + q446) q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payRight 1 _ q62 q63 q4 (@HeckeWeil.Money.payLeaf 0 1 q4)))
           have q449 := HeckeWeil.Money.payScale 1 100 q447 (HeckeWeil.Money.scale 200 q3 + q445 + q446) q3 (@HeckeWeil.Money.payLeft 100 _ _ q446 q3 (@HeckeWeil.Money.payLeft 100 q63 _ q445 q3 (@HeckeWeil.Money.payLeaf 100 100 q3)))
           have q451 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q16) _ (HeckeWeil.Money.payLeaf 0 100 q38)
           have q452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3 + q445) _ q451
           have q453 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 100 100 q16)
           have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3 + q445) _ q453
           have q456 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q3 + q445 + (HeckeWeil.Money.scale 200 q16 + HeckeWeil.Money.scale 0 q38))
           have q457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q3) _ (HeckeWeil.Money.payLeaf 0 1 q4)
           have q458 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q16 + HeckeWeil.Money.scale 0 q38) _ q457
           have q464 := fun (q440 : q62 = q63) (q441 : q38 = q16) (q442 : 0 < q4) (q443 : q3 ≤ q38) => have q450 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q449 (HeckeWeil.Money.weakenEq _ _ q440) :);
             have q455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q452 q454 (HeckeWeil.Money.weakenEq _ _ q441) :); have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q3 (@HeckeWeil.Money.payLeft 100 q63 _ q62 q3
             (@HeckeWeil.Money.payLeaf 100 100 q3))) (@HeckeWeil.Money.payRight 100 _ q446 _ q38 q451) q443 :); have q463 := (fun (q444 : q16 ≤ 0) => have q460 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q16 _
             (@HeckeWeil.Money.payRight 100 _ _ _ q16 q453) (@HeckeWeil.Money.payZero 100 _) q444) q459 :); have q461 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q456 q458 q442) q460 :);
             have q462 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q450 q455) q461 :); (HeckeWeil.Money.crash _ q462 :) :); (HeckeWeil.Money.refuteLe _ _ q463 :)
           have q469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q93 _ q65 (@HeckeWeil.Money.payLeaf 0 2 q65)) (@HeckeWeil.Money.payRight 2 _ _ q93 q67 (@HeckeWeil.Money.payLeft 2 _ q92 q69 q67
             (@HeckeWeil.Money.payLeaf 0 2 q67)))
           let q472 := HeckeWeil.Money.scale 1 q65
           have q473 := HeckeWeil.Money.payZero 2 (q472 + (HeckeWeil.Money.scale 0 q67 + HeckeWeil.Money.scale 4 q68))
           have q474 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q68) _ (HeckeWeil.Money.payLeaf 0 2 q67)
           have q476 := HeckeWeil.Money.payScale 1 2 (q472 + (q92 + q69)) (q472 + (q92 + HeckeWeil.Money.scale 4 q68)) q68 (@HeckeWeil.Money.payRight 2 _ _ q472 q68 (@HeckeWeil.Money.payRight 2 q69 _ q92 q68
             (@HeckeWeil.Money.payLeaf 2 2 q68)))
           have q480 := fun (q465 : q68 = q68) (q466 : 0 < q65) (q467 : 0 < q67) => have q470 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q469 (@HeckeWeil.Money.payRight 2 _ _ _ q68 (@HeckeWeil.Money.payRight 2 q69 _ _ q68
             (@HeckeWeil.Money.payLeaf 2 2 q68))) (HeckeWeil.Money.flipEq _ _ q465) :); have q471 := (HeckeWeil.Money.stepLT _ _ _ q470 (@HeckeWeil.Money.payLt 0 _ _ _ _ q65 (@HeckeWeil.Money.payZero 1 _)
             (@HeckeWeil.Money.payLeft 1 _ _ _ q65 (@HeckeWeil.Money.payLeaf 0 1 q65)) q466) :); have q475 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q473 (HeckeWeil.Money.payRight _ _ _ q472 _ q474) q467 :); have q479 := (fun
             (q468 : q69 < q65) => have q477 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q476 (@HeckeWeil.Money.payLeft 1 q472 q93 _ q65 (@HeckeWeil.Money.payLeaf 1 1 q65)) q468 :); have q478 := (HeckeWeil.Money.stepTT _ _ _ q471
             (HeckeWeil.Money.stepTT _ _ _ q475 q477) :); (HeckeWeil.Money.crash _ q478 :) :); (HeckeWeil.Money.refuteLt _ _ q479 :)
           let q497 := HeckeWeil.Money.scale 184320000 (Real.log 1) + HeckeWeil.Money.scale 20480000 q82
           let q498 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497
           let q499 := HeckeWeil.Money.scale 184320000 q74
           let q500 := q499 + HeckeWeil.Money.scale 184320000 q80
           let q501 := HeckeWeil.Money.scale 204800000 q81
           have q502 := HeckeWeil.Money.payRight _ _ _ q501 _ (HeckeWeil.Money.payLeaf 184320000 204800000 q79)
           have q503 := HeckeWeil.Money.payRight _ _ _ q498 _ (HeckeWeil.Money.payLeft _ _ _ q500 _ q502)
           let q504 := HeckeWeil.Money.scale 184320000 q84
           let q505 := HeckeWeil.Money.scale 20480000 q71 + q504
           let q506 := HeckeWeil.Money.scale 184320000 q83
           let q507 := HeckeWeil.Money.scale 389120000 q72 + q506
           let q508 := HeckeWeil.Money.scale 184320000 q78
           let q509 := q508 + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 4 0)))
           let q510 := q505 + q507 + q509
           let q511 := HeckeWeil.Money.scale 184320000 q79
           have q512 := HeckeWeil.Money.payLeft _ _ _ q511 _ (HeckeWeil.Money.payLeaf 0 204800000 q81)
           have q513 := HeckeWeil.Money.payRight _ _ _ q498 _ (HeckeWeil.Money.payLeft _ _ _ q500 _ q512)
           have q514 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q510 _ q513)
           let q516 := HeckeWeil.Money.scale 0 q81 + q511
           let q517 := q516 + q500
           have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q82)
           have q519 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q518
           have q520 := HeckeWeil.Money.payLeft _ _ _ q510 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q519)
           have q521 := HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payLeft 20480000 q505 _ q507 q71 (@HeckeWeil.Money.payLeft 20480000 _ _ q504 q71 (@HeckeWeil.Money.payLeaf 20480000 20480000 q71)))
           let q522 := HeckeWeil.Money.scale 40960000 q82
           let q523 := HeckeWeil.Money.scale 184320000 (Real.log 1) + q522
           let q524 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q523 + q517
           let q526 := HeckeWeil.Money.scale 40960000 q71
           have q527 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payLeaf 0 184320000 q84)
           have q528 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payLeft _ _ _ q507 _ q527)
           let q529 := q526 + q164
           have q530 := HeckeWeil.Money.payRight _ _ _ q529 _ (@HeckeWeil.Money.payLeft 368640000 _ _ q506 q72 (@HeckeWeil.Money.payLeaf 389120000 368640000 q72))
           have q531 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q530)
           let q532 := HeckeWeil.Money.scale 757760000 q72 + q506
           let q533 := q529 + q532
           let q534 := q533 + q509
           have q535 := HeckeWeil.Money.payScale 184320000 2 (q524 + (q529 + q507 + q509)) (q524 + q534) q72 q531
           have q537 := HeckeWeil.Money.payLeft _ _ _ q522 _ (HeckeWeil.Money.payLeaf 0 184320000 (Real.log 1))
           have q538 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q537
           have q539 := HeckeWeil.Money.payLeft _ _ _ q534 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q538)
           have q542 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q543 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
             (HeckeWeil.Money.payRight _ _ _ q508 _ q542)
           have q544 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405318040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q522) + q517) _
             (HeckeWeil.Money.payRight _ _ _ q533 _ q543)
           have q545 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
           have q546 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q545
           let q547 := q508 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           have q548 := HeckeWeil.Money.payRight _ _ _ q533 _ (HeckeWeil.Money.payRight _ _ _ q547 _ q546)
           have q549 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q524 _ q548)
           have q550 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 184320000 _ q524 _ _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q538)) q549
           have q552 := HeckeWeil.Money.payLeaf 0 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
           have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q552
           have q554 := HeckeWeil.Money.payRight _ _ _ q533 _ (HeckeWeil.Money.payRight _ _ _ q547 _ q553)
           let q555 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q523
           let q556 := q555 + q517
           let q557 := q533 + (q547 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
           have q558 := HeckeWeil.Money.payScale 184320000 1 (q556 + (q533 + (q547 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))
             (q556 + q557) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q556 _ q554)
           have q559 := HeckeWeil.Money.payLeaf 1405133720000 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q559
           have q561 := HeckeWeil.Money.payLeft _ _ _ q517 _ (HeckeWeil.Money.payLeft _ _ _ q523 _ q560)
           have q562 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q558 (HeckeWeil.Money.payLeft _ _ _ q557 _ q561)
           have q563 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q545
           have q564 := HeckeWeil.Money.payRight _ _ _ q533 _ (HeckeWeil.Money.payRight _ _ _ q547 _ q563)
           have q566 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 184320000 q78)
           have q567 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q566
           have q568 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payRight _ _ _ q533 _ q567)
           have q569 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _
             (HeckeWeil.Money.payRight _ _ _ q262 _ q542)
           have q570 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payRight _ _ _ q533 _ q569)
           let q571 := q262 + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
           let q572 := q571 + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
           have q573 := HeckeWeil.Money.payLeft _ _ _ q572 _ (@HeckeWeil.Money.payRight 184320000 q532 _ q529 q83 (@HeckeWeil.Money.payRight 184320000 q506 _ _ q83 (@HeckeWeil.Money.payLeaf 184320000 184320000 q83)))
           have q574 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q570 (HeckeWeil.Money.payRight _ _ _ q556 _ q573)
           have q576 := HeckeWeil.Money.payRight _ _ _ q555 _ (@HeckeWeil.Money.payRight 184320000 q500 _ q516 q80 (@HeckeWeil.Money.payRight 184320000 _ _ q499 q80 (@HeckeWeil.Money.payLeaf 184320000 184320000 q80)))
           let q577 := q526 + q504
           let q578 := q577 + q532
           let q579 := q578 + q572
           have q580 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 184320000 _ _ q556 q84 (@HeckeWeil.Money.payLeft 184320000 q533 _ q572 q84 (@HeckeWeil.Money.payLeft 184320000 q529 _ q532 q84 q527)))
             (HeckeWeil.Money.payLeft _ _ _ q579 _ q576)
           let q583 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497
           let q584 := q499 + HeckeWeil.Money.scale 368640000 q80
           let q585 := q516 + q584
           let q586 := q583 + q585 + q579
           have q587 := HeckeWeil.Money.payScale 20480000 1 q586 (q555 + q585 + q579) q82 (@HeckeWeil.Money.payLeft 20480000 _ _ q579 q82 (@HeckeWeil.Money.payLeft 20480000 _ q555 _ q82
             (@HeckeWeil.Money.payRight 20480000 q497 q523 _ q82 q518)))
           have q588 := HeckeWeil.Money.payScale 20480000 10 q586 (q583 + (q501 + q511 + q584) + q579) q81 (@HeckeWeil.Money.payLeft 204800000 _ _ q579 q81 (@HeckeWeil.Money.payRight 204800000 q585 _ q583 q81
             (@HeckeWeil.Money.payLeft 204800000 q516 _ q584 q81 q512)))
           have q590 := HeckeWeil.Money.payRight _ _ _ q583 _ (@HeckeWeil.Money.payLeft 184320000 _ _ q500 q79 (@HeckeWeil.Money.payRight 184320000 _ q511 q501 q79 (@HeckeWeil.Money.payLeaf 0 184320000 q79)))
           have q591 := HeckeWeil.Money.payRight _ _ _ (q501 + q511) _ (@HeckeWeil.Money.payRight 184320000 _ _ q499 q80 (@HeckeWeil.Money.payLeaf 184320000 184320000 q80))
           have q592 := HeckeWeil.Money.payLeft _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q583 _ q591)
           have q593 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q579 _ q590) q592
           let q594 := q501 + HeckeWeil.Money.scale 0 q79
           have q595 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 q80) _ (HeckeWeil.Money.payLeaf 184320000 184320000 q74)
           have q596 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q594 _ q595)
           let q598 := q594 + (HeckeWeil.Money.scale 368640000 q74 + HeckeWeil.Money.scale 184320000 q80)
           have q599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 973742039764 1)
           have q600 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q599)
           let q601 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1405133720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497 + q598 + q579
           have q602 := HeckeWeil.Money.payScale 140490844 6931 q601 (q583 + q598 + q579) 1 (HeckeWeil.Money.payLeft _ _ _ q579 _ q600)
           have q603 := HeckeWeil.Money.payLeaf 1405133720000 1404908440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q603
           have q605 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q604)
           let q606 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2810042160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497 + q598 + q579
           have q607 := HeckeWeil.Money.payScale 140490844 10000 q601 q606 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q579 _ q605)
           have q608 := HeckeWeil.Money.payLeaf 1405336390000 1404705770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q609 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q608
           have q610 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q609)
           let q611 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497 + q598 + q579
           have q612 := HeckeWeil.Money.payScale 140470577 10000 q611 q606 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q579 _ q610)
           have q613 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 973742039764 1)
           have q614 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q613)
           let q615 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405336390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497 + q598 + q579
           have q616 := HeckeWeil.Money.payScale 140470577 6932 q611 q615 1 (HeckeWeil.Money.payLeft _ _ _ q579 _ q614)
           have q619 := HeckeWeil.Money.payLeaf 1404908440000 427950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q619
           have q621 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q620)
           let q622 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1404908440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497
           let q623 := q622 + q598
           let q624 := q623 + q579
           have q625 := HeckeWeil.Money.payScale 45000 9510 q624 q615 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q579 _ q621)
           have q626 := HeckeWeil.Money.payRight _ _ _ q623 _ (@HeckeWeil.Money.payRight 184320000 q572 _ q578 _ (@HeckeWeil.Money.payRight 184320000 _ _ q571 _ (@HeckeWeil.Money.payRight 184320000 _ _ _ _ q552)))
           let q627 := q578 + (q571 + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
           have q628 := HeckeWeil.Money.payScale 45000 4096 q624 (q623 + q627) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q626
           let q629 := q594 + q500
           let q630 := q622 + q629
           have q631 := HeckeWeil.Money.payRight _ _ _ q630 _ (@HeckeWeil.Money.payRight 184320000 _ q509 q578 q78 (@HeckeWeil.Money.payLeft 184320000 q571 _ _ q78 (@HeckeWeil.Money.payLeft 184320000 q262 q508 _ q78
             (HeckeWeil.Money.payLeaf 0 184320000 q78))))
           have q634 := HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payRight 389120000 _ q532 q577 q72 (@HeckeWeil.Money.payLeft 389120000 _ _ q506 q72 (@HeckeWeil.Money.payLeaf 368640000 389120000 q72)))
           have q635 := HeckeWeil.Money.payLeaf 1404908440000 389120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q636 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q635
           have q637 := HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q636)
           let q638 := HeckeWeil.Money.scale 368640000 q72 + q506
           let q639 := q577 + q638 + q509
           let q640 := HeckeWeil.Money.scale 973742039764 1 + HeckeWeil.Money.scale 1405297560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q497
           have q641 := HeckeWeil.Money.payScale 389120000 1 (q630 + q639) (q640 + q629 + q639) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q639 _ q637)
           have q642 := HeckeWeil.Money.payRight _ _ _ q640 _ (@HeckeWeil.Money.payLeft 389120000 q594 _ q500 q79 (@HeckeWeil.Money.payRight 389120000 _ _ q501 q79 (@HeckeWeil.Money.payLeaf 0 389120000 q79)))
           have q643 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q641 (HeckeWeil.Money.payLeft _ _ _ q639 _ q642)
           have q645 := HeckeWeil.Money.payLeft _ _ _ q638 _ (@HeckeWeil.Money.payLeft 20480000 _ q526 q504 q71 (@HeckeWeil.Money.payLeaf 20480000 20480000 q71))
           let q646 := q501 + HeckeWeil.Money.scale 389120000 q79 + q500
           let q647 := q640 + q646
           have q648 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q645)
           have q649 := HeckeWeil.Money.payLeaf 1405297560000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q650 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 973742039764 1) _ q649
           have q651 := HeckeWeil.Money.payLeft _ _ _ q646 _ (HeckeWeil.Money.payLeft _ _ _ q497 _ q650)
           let q652 := q505 + q638 + q509
           let q653 := q498 + q646
           have q654 := HeckeWeil.Money.payScale 20480000 1 (q647 + q652) (q653 + q652) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q652 _ q651)
           have q655 := HeckeWeil.Money.payRight _ _ _ q505 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q506 q72 (@HeckeWeil.Money.payLeaf 368640000 20480000 q72))
           have q656 := HeckeWeil.Money.payRight _ _ _ q653 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q655)
           have q661 := fun (q481 : q71 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q72) (q482 : q74 < q78) (q483 : q74 = q79 + q80) (q484 : HeckeWeil.Money.scale 10 q81 = HeckeWeil.Money.scale 1 q82)
             (q485 : q83 = q85) (q486 : q78 = q86) (q487 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q488 : Real.log
             (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q489 : Real.log
             (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q490 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
             (q491 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q492 : Real.log 1 = 0) (q493 : q84 = q87) (q494 : q71 = q88) (q495 : q79 = q89) =>
             have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q510 _ q503) q514 (HeckeWeil.Money.weakenEq _ _ q495) :); have q525 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q520)
             (HeckeWeil.Money.payRight _ _ _ q524 _ q521) (HeckeWeil.Money.flipEq _ _ q494) :); have q536 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q524 _ q528) q535 (HeckeWeil.Money.weakenEq _ _ q493) :);
             have q540 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q539 (@HeckeWeil.Money.payZero 184320000 _) (HeckeWeil.Money.weakenEq _ _ q492) :); have q541 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q515 q525)
             (HeckeWeil.Money.stepLL _ _ _ q536 q540) :); have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q544 q550 (@HeckeWeil.Money.weakenEq _ _ q489) :); have q565 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q562
             (HeckeWeil.Money.payRight _ _ _ q556 _ q564) (@HeckeWeil.Money.flipEq _ _ q488) :); have q575 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q568 q574 (HeckeWeil.Money.weakenEq _ _ q486) :);
             have q581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q556 _ q573) q580 (HeckeWeil.Money.weakenEq _ _ q485) :); have q582 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q551 q565)
             (HeckeWeil.Money.stepLL _ _ _ q575 q581) :); have q589 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q587 q588 (@HeckeWeil.Money.flipEq _ _ q484) :); have q597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q593
             (HeckeWeil.Money.payLeft _ _ _ q579 _ q596) (@HeckeWeil.Money.flipEq q74 _ q483) :); have q617 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q602 q607 q491)
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q612 q616 q490) :); have q618 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q589 q597) q617 :); have q632 := (HeckeWeil.Money.payLt _ _ _ _ _ _
             (@HeckeWeil.Money.payLeft 184320000 _ q623 q627 q74 (@HeckeWeil.Money.payRight 184320000 _ q598 q622 q74 (HeckeWeil.Money.payRight _ _ _ q594 _ q595))) q631 q482 :); have q633 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q628 q487) q632 :); have q657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q648 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q654 q656) q481 :); have q660 := (fun (q496 : q72 ≤ q90) =>
             have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q630 _ q634) q643 q496 :); have q658 := (HeckeWeil.Money.stepTL _ _ _ q633 (HeckeWeil.Money.stepLL _ _ _ q644 q657) :);
             have q659 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q541 q582) (HeckeWeil.Money.stepTT _ _ _ q618 q658) :); (HeckeWeil.Money.crash _ q659 :) :); (HeckeWeil.Money.refuteLe _ _ q660 :)
           let q665 := HeckeWeil.Money.scale 0 q68
           have q666 := HeckeWeil.Money.payLeft _ _ _ (q92 + q665) _ (HeckeWeil.Money.payLeaf 2 2 q65)
           let q667 := HeckeWeil.Money.scale 4 q65
           have q668 := HeckeWeil.Money.payRight _ _ _ q667 _ (@HeckeWeil.Money.payLeft 2 q92 _ q665 q67 (@HeckeWeil.Money.payLeaf 2 2 q67))
           have q674 := fun (q662 : q68 = q68) (q663 : q92 < q68) => have q669 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q93 q68 (@HeckeWeil.Money.payRight 2 _ q69 q92 q68 (@HeckeWeil.Money.payLeaf 0 2 q68)))
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q666 q668) (HeckeWeil.Money.weakenEq _ _ q662) :); have q670 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q67 q668) (@HeckeWeil.Money.payRight 1 _ _ q667 q68
             (@HeckeWeil.Money.payRight 1 q665 _ q92 q68 (@HeckeWeil.Money.payLeaf 0 1 q68))) q663 :); have q673 := (fun (q664 : q93 < q68) => have q671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q65
             (@HeckeWeil.Money.payLeft 2 q93 q667 _ q65 (HeckeWeil.Money.payLeaf 2 2 q65))) (@HeckeWeil.Money.payRight 1 _ _ q93 q68 (@HeckeWeil.Money.payRight 1 _ q69 q92 q68 (@HeckeWeil.Money.payLeaf 1 1 q68))) q664 :);
             have q672 := (HeckeWeil.Money.stepLT _ _ _ q669 (HeckeWeil.Money.stepTT _ _ _ q670 q671) :); (HeckeWeil.Money.crash _ q672 :) :); (HeckeWeil.Money.refuteLt _ _ q673 :)
           have q675 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q14 q59)
           have q676 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) q675
           have q677 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q14 q59)
           have q678 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q66) q677
           have q679 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.addNP _ _ q676 q678)
           have q680 := HeckeWeil.Money.DB.mulPP _ _ q679 (scale_pos c.q)
           have q681 := HeckeWeil.Money.DB.mulPP _ _ q678 (scale_pos c.q)
           have q682 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
           have q683 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
           have q684 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
           have q685 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
           have q686 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q684 q685
           have q687 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q683 q686)
           have q688 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q687) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
           have q689 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q688
           have q690 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
           have q691 := HeckeWeil.Money.NormLemma.tr _ _ _ q682 (HeckeWeil.Money.NormLemma.tr _ _ _ q689 q690)
           have q692 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q691
           have q693 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q692
           have q694 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
           have q695 := HeckeWeil.Money.Translate.rpowN (1 / L u + Arch.fog u) 2
           have q696 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
           have q697 := HeckeWeil.Money.NormLemma.ticomm q3 (HeckeWeil.Money.NormLemma.qp 99 0)
           have q698 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q696 q697)
           have q699 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q698
           have q700 := HeckeWeil.Money.NormLemma.tr _ _ _ q699 (HeckeWeil.Money.NormLemma.ti1' q65)
           let q701 := q3 * 100
           have q702 := HeckeWeil.Money.NormLemma.tr _ (1 * q701⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q700
           have q703 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
           have q704 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
           have q705 := HeckeWeil.Money.NormLemma.tr _ _ _ q704 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
           have q706 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q705
           have q707 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q706 q690)
           have q708 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q696 q697) q707
           have q709 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q708)
           have q710 := HeckeWeil.Money.NormLemma.tr _ _ _ q709 (HeckeWeil.Money.NormLemma.ti1' q67)
           have q711 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q701 (1 / 10)))) _ q703 q710
           have q712 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q702 q711
           have q713 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q712 (HeckeWeil.Money.NormLemma.qp_nat 1)
           have q714 := HeckeWeil.Money.NormLemma.tr _ _ _ q713 (HeckeWeil.Money.NormLemma.rpnat q68 1)
           have q715 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (1 / L u) (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10)))) (Nat.cast 2)) _ q695 q714
           have q716 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q693 q694) q715
           have q717 := HeckeWeil.Money.NormLemma.tr _ _ _ q716 (@HeckeWeil.Money.NormLemma.tr _ _ q77 (@HeckeWeil.Money.NormLemma.tiass _ q2 q75) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q76 (@HeckeWeil.Money.NormLemma.rr _)
             (@HeckeWeil.Money.NormLemma.ticomm q2 q75)))
           have q718 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q696 q697) q692
           have q719 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q718)
           have q720 := HeckeWeil.Money.NormLemma.tr _ _ _ q719 (HeckeWeil.Money.NormLemma.ticomm q2 q67)
           have q721 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
           have q722 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ q701 0.1))) _ q721 q720
           have q726 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q56 (r_eq u))
           have q727 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q52 q57) q726
           have q728 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
           have q729 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
           have q731 := fun (q1 : (@Not (@LE.le ℝ _ (q2 * 0.1 * (1 / L u + Arch.fog u) ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1))) :)) => have q723 := (HeckeWeil.Money.Translate.no _ _
             (HeckeWeil.Money.Translate.r_le _ _ _ _ q717 q722) q1 :); have q724 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.refuteLe _ _ q723) :); have q725 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ q681 q724) :);
             have q730 := (HeckeWeil.Money.protectCut _ q439 (HeckeWeil.Money.protectCut _ q464) (HeckeWeil.Money.protectCut _ q480) (HeckeWeil.Money.protectCut _ q661) (HeckeWeil.Money.protectCut _ q674)
             (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q17 2) HeckeWeil.Money.DB.onePos q28) q58 (HeckeWeil.Money.DB.addNP _ _ q676 q678)
             (HeckeWeil.Money.DB.mulLogP _ _ q680) q725 q727 (HeckeWeil.Money.DB.rpLog _ _ _ q50 q51) (@HeckeWeil.Money.DB.logPosLe _ q15 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q35 (t_big u))) q728
             (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl)
             (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos c.q) (HeckeWeil.Money.refuteLe _ _ q723) (@Real.log_exp _) q729 (HeckeWeil.Money.DB.powLog q68 2)
             (HeckeWeil.Money.NormLemma.rr q68) (Real.log_inv q4) (Real.log_inv q66) (HeckeWeil.Money.DB.mulScale 99 0 q3) :); (HeckeWeil.Money.badPair _ _ q60 q730 :)
           exact Classical.byContradiction q731))
  · intro r
    rw [k.shows]
    exact .view (g r).fine
  · intro r
    rw [k.shows]
    intro _ a b e
    exact c.S.tie.stable_view_bop _ (k.good 1 r) a fun σ =>
      p.fresh_padded _ (a σ) (b σ) (e σ)
  · intro r
    rw [k.shows]
    exact uncolored_recipe T dI (g r)
  · exact (tally_balance k p.simple_padded p.cap_padded (fun r => (g r).fine)).trans
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 qi2 qi3 qi4
           let q2 := WC.Bundle.mass (critical c)
           let q3 := Square.tape c.S.toSquare
           have q4 := @Tape.fullR (ActData.script d) c.S.toSquare q3
           have q5 := @instFThOfFlagTheory (Tape.Cut q3) qi2
           let q6 := scale c.q
           have q7 := @Square.instValidTape (ActData.script d) qi1 c.S.toSquare
           let q8 := spread (Tape.ht q3) (Arch.Prepared.padded p)
           let q9 : ℝ := Nat.cast u.t
           let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
           let q11 := Real.log q10
           let q12 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 q11
           let q13 := Real.log q9
           let q14 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 q13
           let q15 := q12 + q14
           let q16 := q15 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q17 := Real.log (Nat.cast (r u))
           let q18 := HeckeWeil.Money.NormLemma.qp 99 0 * q17
           let q19 := q18 ^ 4
           let q20 := q19 * q6
           let q21 := Real.log q20
           let q22 := HeckeWeil.Money.scale 1774592 q21
           let q23 := q22 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q24 := Real.log q19
           have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1774592 q24)
           have q26 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q25)
           let q27 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1 + HeckeWeil.Money.scale 1774592 q17
           let q28 := q27 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q29 := Nat.cast (r u) * q6
           let q30 := Real.log q29
           let q31 := HeckeWeil.Money.scale 1774592 q30
           let q32 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1) + q31
           let q33 := Real.log q6
           let q34 := HeckeWeil.Money.scale 1774592 q33
           let q35 := Real.log q17
           let q36 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 q35
           let q37 := Real.log q18
           let q38 := HeckeWeil.Money.scale 7098368 q37
           let q39 := q36 + q38
           let q40 := q34 + q39
           let q41 := q32 + q40
           let q42 := q28 + q41
           have q43 := HeckeWeil.Money.payRight _ _ _ q32 _ (@HeckeWeil.Money.payRight 7098368 q39 _ q34 q37 (@HeckeWeil.Money.payRight 7098368 q38 _ q36 q37 (@HeckeWeil.Money.payLeaf 7098368 7098368 q37)))
           let q44 := HeckeWeil.Money.scale 0 q24
           let q45 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q44
           let q46 := q45 + q23
           let q47 := q46 + q16
           have q48 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q43)
           let q49 := HeckeWeil.Money.scale 14196736 q37
           let q50 := q36 + q49
           let q51 := q34 + q50
           let q52 := q32 + q51
           let q53 := q28 + q52 + q47
           have q54 := HeckeWeil.Money.payScale 1774592 4 (q42 + q47) q53 q37 q48
           have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q42 _ q26) q54 (@HeckeWeil.Money.weakenEq q24 _ (@HeckeWeil.Money.DB.powLog q18 4))
           have q56 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592 q17) _ q56
           have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q57
           have q59 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q58)
           let q60 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1 + HeckeWeil.Money.scale 1774592 q17
           let q61 := q60 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q62 := q61 + q52
           let q63 := q62 + q47
           have q64 := HeckeWeil.Money.payScale 603862366078962029754396871351556413897027584 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q63 q53 1 q59
           have q65 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q65
           have q67 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q66)
           have q68 := HeckeWeil.Money.payScale 603862366078962029754396871351556413897027584 1 q63 (q60 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q52 + q47) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (HeckeWeil.Money.payLeft _ _ _ q47 _ q67)
           have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q68 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
           have q70 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q70
           have q72 := HeckeWeil.Money.payRight _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q71)
           have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q67) (HeckeWeil.Money.payRight _ _ _ q62 _ q72) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
           have q74 := HeckeWeil.Money.payRight _ _ _ q61 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413889929216 q32 _ q51 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413889929216 _ _ q31 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 603862366078962029754396871351556413889929216 _)))
           let q75 := q15 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 603862366078962029754396871351556413889929216 _) (HeckeWeil.Money.payLeft _ _ _ (q46 + q75) _ q74) (HeckeWeil.Money.flipEq _ _ Real.log_one)
           have q77 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q55 q69) (HeckeWeil.Money.stepLL _ _ _ q73 q76)
           have q78 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payLeft 7098368 _ q45 q23 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q44 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
           let q79 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055440230906 (Real.log 1) + q31 + q51
           let q80 := q61 + q79
           have q81 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q81
           have q83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q82
           let q84 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q44
           let q85 := q84 + q23
           have q86 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q83)
           let q87 := q15 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q88 := q85 + q87
           let q89 := q80 + q88
           have q90 := HeckeWeil.Money.payScale 7098368 1 (q80 + (q85 + q75)) q89 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q80 _ q86)
           have q91 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q91
           have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q92
           have q94 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q93)
           have q95 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q90 (HeckeWeil.Money.payRight _ _ _ q80 _ q94)
           have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q78) q95 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
           have q97 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q97
           have q99 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q98)
           let q100 := q60 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q101 := HeckeWeil.Money.payScale 7098368 2 q89 (q100 + q79 + q88) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q88 _ q99)
           have q102 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055440230906 7098368 (Real.log 1)
           have q103 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q102)
           have q104 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q103)
           have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q94) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q101 q104) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
           let q106 := HeckeWeil.Money.scale 0 q33
           let q107 := q106 + q50
           have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1) _ (HeckeWeil.Money.payLeaf 0 1774592 q17)
           have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q108
           have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274
             (Real.log 1) + q31 + q107) _ q109
           have q111 := HeckeWeil.Money.payLeft _ _ _ q50 _ (HeckeWeil.Money.payLeaf 0 1774592 q33)
           have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274
             (Real.log 1) + q31) _ q111
           have q113 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q112)
           have q114 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q110) q113
           let q115 := HeckeWeil.Money.scale 0 q17
           let q116 := HeckeWeil.Money.scale 603862366078962029754396871351556413904125952 1 + q115
           let q117 := q116 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621341556736
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 (Real.log 1)) _
             (HeckeWeil.Money.payLeaf 1774592 1774592 q30)
           have q119 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q118)
           have q120 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q121 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q9)
           have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q121
           have q123 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q122
           have q124 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q123
           have q125 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q124 (r_eq u))
           have q126 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ q120 q125) (scale_pos c.q)
           have q127 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q126)
           have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ q114 (HeckeWeil.Money.payLeft _ _ _ q88 _ q119) q127
           let q129 := HeckeWeil.Money.scale 0 q13
           let q130 := q12 + q129 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q131 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q23 q84 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q22 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 603862366078962029754396871351556413897027584 _)))
           let q132 := HeckeWeil.Money.scale 3549184 q30
           let q133 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 (Real.log 1) + q132
           let q134 := q117 + (q133 + q107)
           have q135 := HeckeWeil.Money.payLeaf 0 603862366078962029754396871351556413897027584 q13
           have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q12 _ q135)
           have q137 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q136)
           have q138 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q134 _ q131) q137
           let q139 := q22 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q140 := q84 + q139
           have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 q12 _ q129 q11
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 q11))
           have q142 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q141)
           have q143 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
           have q153 := fun (q144 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q145 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q147 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q144 :);
             have q148 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
             (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q145 :); have q152 := (fun (q146 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
             have q150 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q149 q146 :);
             have q151 := (HeckeWeil.Money.stepTT _ _ _ q147 (HeckeWeil.Money.stepTT _ _ _ q148 q150) :); (HeckeWeil.Money.crash _ q151 :) :); (HeckeWeil.Money.refuteLt _ _ q152 :)
           have q154 := HeckeWeil.Money.protectCut _ q153 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q155 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.Bridge.dyadic _ _ _ q143 2) HeckeWeil.Money.DB.onePos q154
           have q156 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
             (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
           have q158 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q157
           have q159 := HeckeWeil.Money.NormLemma.tr _ _ _ q158 (@HeckeWeil.Money.NormLemma.ti1' _)
           have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q159
           have q161 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q160) (HeckeWeil.Money.NormLemma.rr q9)
           have q162 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q161 (t_big u))
           have q163 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q155 q162)
           have q164 := HeckeWeil.Money.payLe _ _ _ _ _ _ q138 q142 (HeckeWeil.Money.flipEq _ _ q163)
           have q165 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeaf 7098368 7098368 q37)
           have q166 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q165)
           let q167 := HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 q11
           let q168 := q167 + q129 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           have q169 := HeckeWeil.Money.payLeft _ _ _ (q140 + q168) _ (HeckeWeil.Money.payRight _ _ _ q117 _ q166)
           have q170 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           have q171 := HeckeWeil.Money.payLeft _ _ _ q139 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q170)
           have q172 := HeckeWeil.Money.payRight _ _ _ (q117 + (q133 + (q106 + q39))) _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q171)
           have q173 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 7098368 q39 _ q106 q35 (@HeckeWeil.Money.payLeft 7098368 q36 _ q38 q35
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 7098368 q35)))
           have q174 := HeckeWeil.Money.payLeft _ _ _ (q45 + q139 + q168) _ (HeckeWeil.Money.payRight _ _ _ q117 _ q173)
           have q181 := fun (q177 : q18 ≤ 0) => have q180 := (fun (q178 : 0 < q17) => have q179 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q17) q178 :); (HeckeWeil.Money.absurdLt _ _ q179 q177 :) :);
             (HeckeWeil.Money.refuteLt _ _ q180 :)
           have q184 := fun (q175 : 0 < q17) => have q183 := (fun (q176 : q18 ≤ 0) => HeckeWeil.Money.badPair _ _ q175 (HeckeWeil.Money.protectCut _ q181 q176) :); (HeckeWeil.Money.refuteLe _ _ q183 :)
           let q186 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
           have q189 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q186) _ (HeckeWeil.Money.payLeaf 0 1 q10)
           have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q17) _ q189
           have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q10) _ (HeckeWeil.Money.payLeaf 1 1 q186)
           have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q17) _ q191
           have q197 := fun (q185 : q186 = q10) (q187 : q186 ≤ q17) => have q193 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q190 q192 (HeckeWeil.Money.flipEq _ _ q185) :); have q196 := (fun (q188 : q17 < q10) =>
             have q194 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q186 q17 q192 (@HeckeWeil.Money.payLeft 1 _ _ _ q17 (@HeckeWeil.Money.payLeaf 1 1 q17)) q187) (@HeckeWeil.Money.payLt 0 _ _ _ q17 q10
             (@HeckeWeil.Money.payLeft 1 _ _ _ q17 (@HeckeWeil.Money.payLeaf 1 1 q17)) q190 q188) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q193 q194) :) :); (HeckeWeil.Money.refuteLt _ _ q196 :)
           have q198 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q199 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
           have q200 := HeckeWeil.Money.protectCut _ q197 (HeckeWeil.Money.DB.rpLog _ _ _ q198 q199) (HeckeWeil.Money.DB.logPosLe _ _ q120 q125)
           have q201 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q10) _ _ _ (HeckeWeil.Money.Bridge.right q17) (HeckeWeil.Money.DB.mulPP _ _ q155 q162) q200
           have q202 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q184 q201)
           have q203 := HeckeWeil.Money.payLe _ _ _ _ _ _ q169 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q172 q174) (HeckeWeil.Money.weakenEq _ _ q202)
           have q204 := HeckeWeil.Money.stepLL _ _ _ q128 (HeckeWeil.Money.stepLL _ _ _ q164 q203)
           have q205 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q96 q105) q204
           have q206 := HeckeWeil.Money.payLeft _ _ _ q168 _ (@HeckeWeil.Money.payRight 1774592 _ q139 q45 q21 (@HeckeWeil.Money.payLeft 1774592 _ q22 _ q21 (@HeckeWeil.Money.payLeaf 0 1774592 q21)))
           let q207 := HeckeWeil.Money.scale 603862366078962029754396871351556413911224320 q35 + q38
           let q208 := q117 + (q133 + (q106 + q207))
           let q209 := HeckeWeil.Money.scale 1774592 q24
           let q210 := HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q209
           let q211 := HeckeWeil.Money.scale 0 q21
           let q212 := q210 + (q211 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))))
           let q213 := q212 + q168
           have q214 := HeckeWeil.Money.payLeft _ _ _ q213 _ (@HeckeWeil.Money.payRight 1774592 _ _ q117 q33 (@HeckeWeil.Money.payRight 1774592 _ _ q133 q33 (@HeckeWeil.Money.payLeft 1774592 q106 q34 q207 q33
             (HeckeWeil.Money.payLeaf 0 1774592 q33))))
           have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1774592 _ _ q208 q24 (@HeckeWeil.Money.payLeft 1774592 _ _ q168 q24 (@HeckeWeil.Money.payLeft 1774592 q45 _ _ q24 q25))) q214
           have q216 := HeckeWeil.Money.DB.evenPos _ 4 (HeckeWeil.Money.protectCut _ q184 q201)
           have q217 := HeckeWeil.Money.DB.mulPP _ _ q216 (scale_pos c.q)
           have q218 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q217)
           have q219 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q208 _ q206) q215 q218
           let q220 := q34 + q207
           let q221 := q133 + q220
           have q222 := HeckeWeil.Money.payLeaf 14196736 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621327360000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q222
           have q224 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q223)
           let q225 := q116 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q221 + q213
           let q226 := q117 + q221
           have q227 := HeckeWeil.Money.payScale 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132736 10000 q225 (q226 + q213) (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q213 _ q224)
           have q228 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1
           have q229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.payLeft _ _ _ q115 _ q228)
           have q230 := HeckeWeil.Money.payLeft _ _ _ q213 _ (HeckeWeil.Money.payLeft _ _ _ q221 _ q229)
           let q231 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + q115
           let q232 := q231 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q233 := q232 + q221
           have q234 := HeckeWeil.Money.payScale 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132736 6932 q225 (q233 + q213) 1 q230
           have q235 := HeckeWeil.Money.payLt _ _ _ _ _ _ q227 q234 HeckeWeil.Money.LogConst.upper
           have q236 := HeckeWeil.Money.payRight _ _ _ q233 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q168 q212 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ _ _
             (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ _ _ _ q70)))
           have q237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q167 _ q135)
           have q238 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q237)
           have q239 := HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q238 (@HeckeWeil.Money.DB.logPosLe _ q9 (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q161 (t_big u)))
           have q240 := HeckeWeil.Money.payRight _ _ _ q232 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ q133 q220 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ _ q132 _
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _)))
           let q241 := q167 + q14 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q242 := q212 + q241
           let q243 := HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log 1) + q132 + q220
           have q244 := HeckeWeil.Money.payLeaf 14196736 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q244
           have q246 := HeckeWeil.Money.payLeft _ _ _ q243 _ (HeckeWeil.Money.payRight _ _ _ q231 _ q245)
           let q247 := q231 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641564498426
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q248 := q247 + q243
           have q249 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 1 (q232 + q243 + q242) (q248 + q242)
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q242 _ q246)
           have q250 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q251 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q250)
           have q252 := HeckeWeil.Money.payRight _ _ _ q248 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q251)
           have q258 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
           have q262 := fun (q253 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q254 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q256 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
             (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q253 :);
             have q257 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
             (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q254 :); have q261 := (fun (q255 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
             have q259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q258 q255 :);
             have q260 := (HeckeWeil.Money.stepTT _ _ _ q256 (HeckeWeil.Money.stepTL _ _ _ q257 q259) :); (HeckeWeil.Money.crash _ q260 :) :); (HeckeWeil.Money.refuteLe _ _ q261 :)
           have q263 := HeckeWeil.Money.protectCut _ q262 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q264 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
             (HeckeWeil.Money.Bridge.dyadic _ _ _ q143 1) HeckeWeil.Money.DB.onePos q263
           have q265 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q242 _ q240) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q249 q252) q264
           have q266 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q219 q235) (HeckeWeil.Money.stepLT _ _ _ q239 q265)
           have q267 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q268 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q267)
           have q269 := HeckeWeil.Money.payRight _ _ _ q248 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q268)
           have q270 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106
             (Real.log 1)
           have q271 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q270)
           let q272 := q211 + HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           let q273 := q210 + q272
           have q274 := HeckeWeil.Money.payLeft _ _ _ (q273 + q241) _ (HeckeWeil.Money.payRight _ _ _ q247 _ q271)
           have q283 := fun (q275 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q276 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q278 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
             (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q275 :);
             have q279 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
             (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q276 :); have q282 := (fun (q277 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q280 := (HeckeWeil.Money.stepTL _ _ _ q279
             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q277) :);
             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q278 q280) :) :); (HeckeWeil.Money.refuteLe _ _ q282 :)
           have q284 := HeckeWeil.Money.protectCut _ q283 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
           have q285 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q143 _ _ _ (HeckeWeil.Money.Bridge.right 1) q155 q284
           have q286 := HeckeWeil.Money.payLeaf 603862366078962029754396871351556413897027584 603862366078962029754396871351556413897027584 q11
           have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q286)
           let q288 := HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1) + q132
           have q289 := HeckeWeil.Money.payRight _ _ _ (q247 + (q288 + q220)) _ (HeckeWeil.Money.payRight _ _ _ q273 _ q287)
           have q290 := HeckeWeil.Money.payRight _ _ _ q288 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q207 _ q34 q35 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ _ q38 q35
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413911224320 603862366078962029754396871351556413897027584 q35)))
           let q291 := q15 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
           let q292 := q273 + q291
           have q293 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q290)
           have q294 := HeckeWeil.Money.payLe _ _ _ _ _ _ q289 q293 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q17 q35 (HeckeWeil.Money.Bridge.right q17) (HeckeWeil.Money.DB.mulPP _ _ q155 q162) q200)
           have q295 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q269 q274 q285) q294
           have q296 := HeckeWeil.Money.payRight _ _ _ q288 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413904125952 q39 _ q34 q35 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q36 _ q38 q35
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 q35)))
           let q297 := HeckeWeil.Money.scale 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 1 + q115
           let q298 := q297 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q299 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q296)
           let q300 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 q35
           let q301 := q34 + (q300 + q38)
           let q302 := q288 + q301
           have q303 := HeckeWeil.Money.payLeaf 6038623660789620297543968713515564138970275840000000000000000000000000000000000000000000000000000000603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 1
           have q304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q303)
           have q305 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q302 _ q304)
           have q306 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641564498426 77294382858107139808562799532999220979728121856
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q306
           have q308 := HeckeWeil.Money.payLeft _ _ _ q302 _ (HeckeWeil.Money.payRight _ _ _ q231 _ q307)
           let q309 := q247 + q302 + q292
           have q310 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 128 q309 (q231 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q302 + q292) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q292 _ q308)
           have q311 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q305) (HeckeWeil.Money.payNeg _ _ _ _ q310)
           let q312 := q288 + q40
           let q313 := q35 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q314 := HeckeWeil.Money.payScale 1774592 340282366920938463463374607431768211456 (q298 + q312 + q292) q309 q313 q311
           have q315 := HeckeWeil.Money.payLeft _ _ _ q292 _ (@HeckeWeil.Money.payLeft 1774592 q298 _ q312 q17 (@HeckeWeil.Money.payLeft 1774592 q297 q27 _ q17 (@HeckeWeil.Money.payRight 1774592 q115 _ _ q17
             (HeckeWeil.Money.payLeaf 0 1774592 q17))))
           have q316 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q17) 128 q201
           have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log 1)) _
             (HeckeWeil.Money.payLeaf 1774592 1774592 q30)
           let q318 := q27 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q319 := HeckeWeil.Money.payRight _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q40 _ q317)
           have q320 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621292620282 1774592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q320
           have q322 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q321)
           let q323 := q27 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621294394874
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q41
           have q324 := HeckeWeil.Money.payScale 1774592 1 (q318 + q41 + q292) (q323 + q292) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q292 _ q322)
           have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1774592 q21)
           have q326 := HeckeWeil.Money.payLeft _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q325)
           have q327 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q324 (HeckeWeil.Money.payRight _ _ _ q323 _ q326)
           let q329 := HeckeWeil.Money.NormLemma.qp 199999999999999999999 0 * q2
           let q330 := q329 + q8
           let q336 := HeckeWeil.Money.scale 2 q20
           let q337 := HeckeWeil.Money.scale 2 q8
           have q338 := HeckeWeil.Money.payLeft _ _ _ q337 _ (HeckeWeil.Money.payLeaf 2 2 q329)
           have q339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q330 + (HeckeWeil.Money.scale 2 q29 + q336)) _ q338
           let q340 := HeckeWeil.Money.scale 4 q329
           have q341 := HeckeWeil.Money.payRight _ _ _ q340 _ (HeckeWeil.Money.payLeaf 2 2 q8)
           have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q330 + (HeckeWeil.Money.scale 2 q29 + q336)) _ q341
           have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q330) _ (@HeckeWeil.Money.payLeft 2 _ _ q336 q29 (@HeckeWeil.Money.payLeaf 0 2 q29))
           have q345 := HeckeWeil.Money.payRight _ _ _ (q340 + HeckeWeil.Money.scale 4 q8) _ q344
           let q347 := q340 + q337
           let q348 := HeckeWeil.Money.scale 2 q330
           have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 2 2 q20)
           have q350 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q349)
           let q353 := HeckeWeil.Money.scale 4 q20
           have q354 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeaf 0 1 q29)
           have q355 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q354)
           let q357 := HeckeWeil.Money.scale 2 q329
           let q358 := q357 + q337
           let q359 := HeckeWeil.Money.scale 1 q29
           have q360 := HeckeWeil.Money.payScale 1 2 (q358 + (q348 + (q359 + q336))) (q358 + (q348 + (q359 + q353))) q20 (@HeckeWeil.Money.payRight 2 _ _ _ q20 (@HeckeWeil.Money.payRight 2 _ _ q348 q20
             (@HeckeWeil.Money.payRight 2 q336 q353 _ q20 (HeckeWeil.Money.payLeaf 2 2 q20))))
           have q361 := HeckeWeil.Money.payRight _ _ _ q358 _ (@HeckeWeil.Money.payRight 1 _ _ q348 q29 (@HeckeWeil.Money.payLeft 1 q359 _ q336 q29 (@HeckeWeil.Money.payLeaf 1 1 q29)))
           have q365 := fun (q328 : q330 = q330) (q331 : q29 < q330) (q332 : q8 ≤ q20) (q333 : 0 < q29) (q334 : q329 ≤ 0) => have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q330
             (@HeckeWeil.Money.payLeft 2 _ _ _ q330 (@HeckeWeil.Money.payLeaf 0 2 q330))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q339 q342) (HeckeWeil.Money.weakenEq _ _ q328) :); have q346 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q345
             (@HeckeWeil.Money.payRight 2 _ _ _ q330 (@HeckeWeil.Money.payLeft 2 _ _ _ q330 (@HeckeWeil.Money.payLeaf 0 2 q330))) q331 :); have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (@HeckeWeil.Money.payLeft 2 _ _ _ q8 q341) q350 q332 :); have q352 := (HeckeWeil.Money.stepLT _ _ _ q343 (HeckeWeil.Money.stepTL _ _ _ q346 q351) :); have q356 := (HeckeWeil.Money.payLt _ _ _ _ _ _
             (@HeckeWeil.Money.payZero 1 _) q355 q333 :); have q364 := (fun (q335 : q336 < q29) => have q362 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q329 _ (@HeckeWeil.Money.payLeft 2 _ q347 _ q329 q338)
             (@HeckeWeil.Money.payZero 2 _) q334) (HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q361 q335) :); have q363 := (HeckeWeil.Money.stepTT _ _ _ q352 (HeckeWeil.Money.stepTT _ _ _ q356 q362) :); (HeckeWeil.Money.crash _ q363 :) :);
             (HeckeWeil.Money.refuteLt _ _ q364 :)
           have q366 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
           have q367 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
           have q368 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
           have q369 := HeckeWeil.Money.NormLemma.tr _ _ _ q366 (HeckeWeil.Money.NormLemma.tr _ _ _ q367 q368)
           have q370 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q369
           have q371 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q370
           have q372 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
           have q373 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q371 q372)
           have q374 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q373)
           have q375 := HeckeWeil.Money.NormLemma.nene (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
           have q376 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q373 (HeckeWeil.Money.NormLemma.tr _ _ _ q374 q375)
           have q377 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 99999999999999999999 0 199999999999999999999 0 rfl
           have q378 := HeckeWeil.Money.NormLemma.tr _ (OfScientific.ofScientific 1 false 20 + - -OfScientific.ofScientific 1 false 20) _ (HeckeWeil.Money.Translate.rsub C0 (-C0)) (HeckeWeil.Money.NormLemma.tr _ _ _ q376 q377)
           have q379 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q378 (HeckeWeil.Money.NormLemma.rr q2)
           have q380 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q379 (HeckeWeil.Money.NormLemma.rr q8)
           have q381 := HeckeWeil.Money.NormLemma.ticomm q6 (Nat.cast (r u))
           have q382 := HeckeWeil.Money.Translate.r_le _ (q6 * X u) _ _ q380 q381
           have q384 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.qp_nat 99)
           have q385 := HeckeWeil.Money.NormLemma.ticomm q17 (HeckeWeil.Money.NormLemma.qp 99 0)
           have q386 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q384 q385) (HeckeWeil.Money.NormLemma.qp_nat 3)
           have q387 := HeckeWeil.Money.NormLemma.tr _ _ _ q386 (HeckeWeil.Money.NormLemma.rpnat q18 3)
           have q388 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q17 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) q387
           have q389 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q388
           have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (HeckeWeil.Money.NormLemma.ticomm q6 q19)
           have q391 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q390
           have q392 := @ActData.nf E u d
           have q393 := @ActData.gal E u d
           have q394 := @Tensor._proof_1 E u d
           have q395 := @TensorModel.tensor qi2 (VPlace (ActData.script d).K d.arena.p) (Fee (ActData.script d)) VPlace.instFintype VPlace.weight (site c) T
           have q396 := @Arch.Prepared.height_padded qi2 _ _ _ _ _ _ q7 _ _ _ _ _ _ qi4 _ _ p (@Model.calibrated _ qi1 qi2 _ q395)
           let q398 := q24 + q33
           let q399 := Real.log q2
           let q400 := Real.log q329
           let q401 := Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + q399
           let q402 := q17 + q33
           let q403 := HeckeWeil.Money.scale 4 q37
           let q404 := HeckeWeil.Money.scale 1 q18
           let q405 := HeckeWeil.Money.scale 100 q17
           have q435 := HeckeWeil.Money.DB.scaleSame 199999999999999999999 0 q2
           have q438 := fun (q433 : 0 < q329) => have q437 := (fun (q434 : q2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q435 q434) q433 :); (HeckeWeil.Money.refuteLe _ _ q437 :)
           have q442 := fun (q397 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q10 ≤ q17 → Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0) < 1 → q21 = q398 → q399 ≤ q21 → q400 = q401 → q30 = q402 → 0 < q29 → q17 ≤ q186 → q186 = q10 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13 → HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → 0 ≤ q9 → q8 ≤ q20 → q29 < q330 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q24 = q403 → q404 = q405 → q330 = q330 → q18 ≤ 0)
             (q406 : q21 = q398) (q407 : 0 < q18) (q408 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q409 : q10 ≤ q17) (q410 : Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q411 : q30 = q402) (q412 : 0 < q29) (q413 : q17 ≤ q186) (q414 : q186 = q10) (q415 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q416 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q417 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q418 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q419 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q420 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q421 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q422 : Real.log 1 = 0) (q423 : 0 ≤ q9) (q424 : q8 ≤ q20) (q425 : q2 ≤ q20) (q426 : q29 < q330) (q427 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q428 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q429 : q24 = q403) (q430 : q404 = q405) (q431 : q330 = q330) => have q441 := (fun (q432 : 0 < q329) => have q439 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q438 q432) q425 :);
             have q440 := (q397 q408 q409 q410 q406 q439 (HeckeWeil.Money.DB.mulLogP _ _ q432) q411 q412 q413 q414 q415 q416 q417 q418 q419 q420 q421 q422 q423 q424 q426 q427 q428 q429 q430 q431 :);
             (HeckeWeil.Money.badPair _ _ q407 q440 :) :); (HeckeWeil.Money.refuteLt _ _ q441 :)
           let q445 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q400
           have q475 := HeckeWeil.Money.payRight _ _ _ q134 _ (@HeckeWeil.Money.payLeft 1774592 _ _ q87 q24 (@HeckeWeil.Money.payLeft 1774592 q84 _ q272 q24 (@HeckeWeil.Money.payRight 1774592 q44 q209 _ q24
             (HeckeWeil.Money.payLeaf 0 1774592 q24))))
           have q476 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q475 (@HeckeWeil.Money.payLeft 1774592 q134 _ _ q33 (@HeckeWeil.Money.payRight 1774592 _ _ q117 q33 (@HeckeWeil.Money.payRight 1774592 q107 q51 q133 q33 q111)))
           let q478 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q209 + q272 + q87
           have q479 := HeckeWeil.Money.payLeft _ _ _ q478 _ (@HeckeWeil.Money.payRight 7098368 _ _ q117 q37 (@HeckeWeil.Money.payRight 7098368 q40 q51 q133 q37 (@HeckeWeil.Money.payRight 7098368 q39 q50 q34 q37 q165)))
           have q480 := HeckeWeil.Money.payRight _ _ _ (q117 + (q133 + q40)) _ (@HeckeWeil.Money.payLeft 7098368 _ q273 q87 _ (@HeckeWeil.Money.payLeft 7098368 _ q210 q272 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q209 _ q170)))
           have q481 := HeckeWeil.Money.payRight _ _ _ q34 _ (@HeckeWeil.Money.payLeft 7098368 q36 _ q38 q35 (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 7098368 q35))
           have q482 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q481)
           have q483 := HeckeWeil.Money.payLeft _ _ _ (q273 + q87) _ q482
           have q487 := HeckeWeil.Money.payLeft _ _ _ q130 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q272 q210 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q211 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 603862366078962029754396871351556413897027584 _)))
           have q488 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q226 _ q487) (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ q226 q13
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q130 q87 q273 q13 q136))
           have q492 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q493 := HeckeWeil.Money.payRight _ _ _ q210 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q492)
           have q494 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q493)
           have q495 := HeckeWeil.Money.payRight _ _ _ q232 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 q133 _ q220 _
             (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 _ _ q132 _
             (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999924180602367289424687657836333377662055447329274 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999922972877635131500628149042590674549227653274106 _)))
           let q496 := q210 + (q211 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q497 := HeckeWeil.Money.payLeft _ _ _ (q496 + q241) _ q495
           have q503 := fun (q498 : 0 < q10) (q499 : 0 ≤ q9) => have q502 := (fun (q500 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q500 q499) q498 :);
             (HeckeWeil.Money.refuteLe _ _ q502 :)
           let q507 := HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211283100603380 (Real.log 1) + q132
           have q508 := HeckeWeil.Money.payRight _ _ _ q507 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q207 _ q34 q35 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413897027584 _ q300 q38 q35
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413911224320 603862366078962029754396871351556413897027584 q35)))
           let q509 := q496 + q291
           have q510 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q508)
           have q512 := HeckeWeil.Money.payRight _ _ _ q507 _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413904125952 q39 _ q34 q35 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q36 q300 q38 q35
             (@HeckeWeil.Money.payLeaf 603862366078962029754396871351556413904125952 603862366078962029754396871351556413904125952 q35)))
           let q513 := q297 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q514 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q513 _ q512)
           have q515 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q514 (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 _ _ q509 _ (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q513 _ _ _
             (@HeckeWeil.Money.payLeft 603862366078962029754396871351556413904125952 q297 q231 _ _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q303))))
           let q516 := q507 + q301
           have q517 := HeckeWeil.Money.payLeaf 14196736 77294382858107139808562799532999220979728121856 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q517
           have q519 := HeckeWeil.Money.payLeft _ _ _ q516 _ (HeckeWeil.Money.payRight _ _ _ q231 _ q518)
           let q520 := q232 + q516 + q509
           have q521 := HeckeWeil.Money.payScale 603862366078962029754396871351556413904125952 128 q520 (q231 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) + q516 + q509) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q509 _ q519)
           have q522 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q515 (HeckeWeil.Money.payNeg _ _ _ _ q521)
           let q523 := q507 + q40
           have q524 := HeckeWeil.Money.payScale 1774592 340282366920938463463374607431768211456 (q513 + q523 + q509) q520 q313 q522
           have q525 := HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payLeft 1774592 q513 _ q523 q17 (@HeckeWeil.Money.payLeft 1774592 q297 q27 _ q17 (@HeckeWeil.Money.payRight 1774592 q115 _ _ q17
             (HeckeWeil.Money.payLeaf 0 1774592 q17))))
           have q530 := fun (q526 : 0 < q18) => have q529 := (fun (q527 : q17 ≤ 0) => have q528 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q17) q527 :); (HeckeWeil.Money.absurdLe _ _ q528 q526 :) :);
             (HeckeWeil.Money.refuteLe _ _ q529 :)
           have q533 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log 1)
           have q534 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q132 _ q533)
           let q535 := q27 + (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 77294382858107139808562799532999220979742318592 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q536 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q535 _ q534)
           have q537 := HeckeWeil.Money.payLeaf 77294382858107139808562799532999220979742318592 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q538 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q537
           have q539 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q538)
           let q540 := q318 + q312
           have q541 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 1 (q535 + q312 + q509) (q540 + q509)
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q509 _ q539)
           have q542 := HeckeWeil.Money.payLeft _ _ _ q291 _
             (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ q272 q210 _
             (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _ _ q211 _
             (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213171199999999999999999999999999999999999999999999999999999999923576740001210462657903439462026105641550301690 _)))
           have q543 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q541 (HeckeWeil.Money.payRight _ _ _ q540 _ q542)
           have q549 := fun (q544 : q445 < q30) (q545 : 0 < q29) => have q548 := (fun (q546 : q29 ≤ q357) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q29 q30 (HeckeWeil.Money.Bridge.right q29) _ q357 q445
             (@HeckeWeil.Money.Bridge.dyadic _ q329 q400 (@HeckeWeil.Money.Bridge.right q329) 1) q545 q546) q544 :); (HeckeWeil.Money.refuteLe _ _ q548 :)
           let q554 := q210 + q23
           have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q82
           have q556 := HeckeWeil.Money.payRight _ _ _ q554 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q555)
           let q557 := q554 + q16
           let q558 := q323 + q557
           have q559 := HeckeWeil.Money.payScale 1733 4096 q558 (q323 + (q554 + q291)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q323 _ q556)
           have q560 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213171200000000000000000000000000000000000000000000000000000000000871122859317602466466238995025326621294394874 32965126 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q561 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 603862366078962029754396871351556413897027584
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q560
           have q562 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q561)
           have q563 := HeckeWeil.Money.payScale 1733 19022 q558 (q42 + q557) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q557 _ q562)
           have q569 := fun (q443 : q404 = q405 → q186 = q10 → 0 < q18 → q17 ≤ q186 → 0 < q10) (q444 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 340282366920938463463374607431768211456 q313 ≤ q17 → q11 ≤ q35 → Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q11 = Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q13 → q37 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q35 → q21 = q398 → q399 ≤ q21 → q400 = q401 → q30 = q402 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13 → HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q24 = q403 → q445 < q30)
             (q446 : q330 = q330 → q29 < q330 → q8 ≤ q20 → q357 < q29 → q29 ≤ q336) (q447 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             (q448 : q10 ≤ q17) (q449 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q450 : q21 = q398) (q451 : q399 ≤ q21) (q452 : q400 = q401) (q453 : q30 = q402) (q454 : 0 < q29) (q455 : q17 ≤ q186) (q456 : q186 = q10)
             (q457 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q458 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q459 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q460 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q461 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q462 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q463 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q464 : Real.log 1 = 0) (q465 : 0 ≤ q9) (q466 : q8 ≤ q20) (q467 : q29 < q330) (q468 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q469 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q470 : q24 = q403) (q471 : q404 = q405) (q472 : q330 = q330) => have q474 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ q53 _ (@HeckeWeil.Money.payLe 1774592 _ _ q53 q24 q403
             (HeckeWeil.Money.payRight _ _ _ q42 _ q26) q54 (@HeckeWeil.Money.weakenEq q24 q403 q470)) (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 q53 q63 _ _ _ q64 q68 (@HeckeWeil.Money.flipEq _ _ q469)))
             (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 _ q63 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q67) (HeckeWeil.Money.payRight _ _ _ q62 _ q72)
             (@HeckeWeil.Money.flipEq _ _ q468)) (@HeckeWeil.Money.payLe 603862366078962029754396871351556413889929216 _ _ _ _ _ (@HeckeWeil.Money.payZero 603862366078962029754396871351556413889929216 _) (HeckeWeil.Money.payLeft _ _ _
             (q46 + q75) _ q74) (@HeckeWeil.Money.flipEq _ _ q464))) :); have q477 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1774592 _ q88 q134 q21 (@HeckeWeil.Money.payLeft 1774592 _ q85 q87 q21
             (@HeckeWeil.Money.payRight 1774592 q272 q23 q84 q21 q325))) q476 (HeckeWeil.Money.weakenEq _ _ q450) :); have q568 := (fun (q473 : 0 < q18) => have q484 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q479
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 q483) (@HeckeWeil.Money.weakenEq q37 _ (@HeckeWeil.Money.DB.mulLogP _ q17 q473)) :); have q485 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1774592 _ _ _ q402 q30 q114
             (HeckeWeil.Money.payLeft _ _ _ q88 _ q119) (@HeckeWeil.Money.flipEq q30 q402 q453)) (HeckeWeil.Money.stepLL _ _ _ q477 q484) :); have q486 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _
             (@HeckeWeil.Money.payLe 7098368 _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q78) q95 (@HeckeWeil.Money.weakenEq _ _ q462)) (@HeckeWeil.Money.payLe 7098368 _ q89 _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q94)
             (HeckeWeil.Money.payPlus _ _ _ _ _ _ q101 q104) (@HeckeWeil.Money.weakenEq _ _ q461))) q485 :); have q489 := (HeckeWeil.Money.DB.mulLogP _ _ (q443 q471 q456 q473 q455) :); have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q488
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ q213 q226 q11 (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q130 q168 q212 q11 q141)) (HeckeWeil.Money.flipEq _ _ q489) :);
             have q491 := (HeckeWeil.Money.stepLT _ _ _ q490
             (@HeckeWeil.Money.payLt 871122859317602466466238995025326621317120000000000000000000000000000000000000000000000000000000000087112285931760246646623899502532662132735 _ q225 _ _ _ q227 q234 q463) :);
             have q504 := (HeckeWeil.Money.protectCut _ q503 (q443 q471 q456 q473 q455) q465 :); have q505 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q143 _ _ _ (HeckeWeil.Money.Bridge.right 1) q504 q449 :);
             have q506 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 603862366078962029754396871351556413897027584 _ _ _ _ q13 q236 q238 q457) (HeckeWeil.Money.payLt _ _ _ _ _ _ q494 q497 q505) :);
             have q511 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 _ _ _ q11
             (@HeckeWeil.Money.payRight 603862366078962029754396871351556413897027584 q291 q241 q496 q11 q287)) q510 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q17 q35 (HeckeWeil.Money.Bridge.right q17)
             (q443 q471 q456 q473 q455) q448) :); have q531 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q17) 128 (HeckeWeil.Money.protectCut _ q530 q473) :); have q532 := (HeckeWeil.Money.stepLL _ _ _ q511
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q525 q531) :); have q550 := (q444 q447 q531 (@HeckeWeil.Money.Bridge.cmpLe _ q10 q11 (HeckeWeil.Money.Bridge.right q10) _ q17 q35 (HeckeWeil.Money.Bridge.right q17)
             (q443 q471 q456 q473 q455) q448) q505 q489 (HeckeWeil.Money.DB.mulLogP _ _ q473) q450 q451 q452 q453 q457 q458 q459 q460 q461 q462 q463 q464 q468 q469 q470 :); have q551 := (q446 q472 q467 q466
             (HeckeWeil.Money.protectCut _ q549 q550 q454) :); have q552 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q29) _ q336 _ (@HeckeWeil.Money.Bridge.dyadic _ q20 q21
             (@HeckeWeil.Money.Bridge.right q20) 1) q454 q551 :); have q553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q319) q327 q552 :); have q564 := (HeckeWeil.Money.stepLL _ _ _ q553
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q559 q563 q458) :); have q565 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q536 q543 q447) q564 :); have q566 := (HeckeWeil.Money.stepTT _ _ _
             (HeckeWeil.Money.stepTT _ _ _ q491 q506) (HeckeWeil.Money.stepLT _ _ _ q532 q565) :); have q567 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q474 q486) q566 :); (HeckeWeil.Money.crash _ q567 :) :);
             (HeckeWeil.Money.refuteLt _ _ q568 :)
           let q575 := HeckeWeil.Money.scale 0 q18
           let q576 := HeckeWeil.Money.scale 100 q10 + HeckeWeil.Money.scale 100 q186
           let q577 := q405 + q575 + q576
           have q578 := HeckeWeil.Money.payScale 1 1 q577 (q405 + q404 + q576) q18 (@HeckeWeil.Money.payLeft 1 _ _ _ q18 (@HeckeWeil.Money.payRight 1 _ q404 q405 q18 (@HeckeWeil.Money.payLeaf 0 1 q18)))
           have q579 := HeckeWeil.Money.payScale 1 100 q577 (HeckeWeil.Money.scale 200 q17 + q575 + q576) q17 (@HeckeWeil.Money.payLeft 100 _ _ q576 q17 (@HeckeWeil.Money.payLeft 100 q405 _ q575 q17 (@HeckeWeil.Money.payLeaf 100 100 q17)))
           have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q10) _ (HeckeWeil.Money.payLeaf 0 100 q186)
           have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q17 + q575) _ q581
           have q583 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q186) _ (HeckeWeil.Money.payLeaf 100 100 q10)
           have q584 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q17 + q575) _ q583
           have q586 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q17 + q575 + (HeckeWeil.Money.scale 200 q10 + HeckeWeil.Money.scale 0 q186))
           have q587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q17) _ (HeckeWeil.Money.payLeaf 0 1 q18)
           have q588 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q10 + HeckeWeil.Money.scale 0 q186) _ q587
           have q594 := fun (q570 : q404 = q405) (q571 : q186 = q10) (q572 : 0 < q18) (q573 : q17 ≤ q186) => have q580 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q578 q579 (HeckeWeil.Money.weakenEq _ _ q570) :);
             have q585 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q582 q584 (HeckeWeil.Money.weakenEq _ _ q571) :); have q589 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q17
             (@HeckeWeil.Money.payLeft 100 q405 _ q404 q17 (@HeckeWeil.Money.payLeaf 100 100 q17))) (@HeckeWeil.Money.payRight 100 _ q576 _ q186 q581) q573 :); have q593 := (fun (q574 : q10 ≤ 0) => have q590 := (HeckeWeil.Money.stepLL _ _ _
             (@HeckeWeil.Money.payLe 100 _ _ _ q10 _ (@HeckeWeil.Money.payRight 100 _ _ _ q10 q583) (@HeckeWeil.Money.payZero 100 _) q574) q589 :); have q591 := (HeckeWeil.Money.stepTL _ _ _
             (HeckeWeil.Money.payLt _ _ _ _ _ _ q586 q588 q572) q590 :); have q592 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q580 q585) q591 :); (HeckeWeil.Money.crash _ q592 :) :); (HeckeWeil.Money.refuteLe _ _ q593 :)
           let q617 := HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 q13
           let q618 := q617 + HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           let q619 := q167 + q618
           let q620 := q619 + (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q621 := q49 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q622 := HeckeWeil.Money.scale 3549184 q21
           let q623 := q622 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q624 := HeckeWeil.Money.payLeft _ _ _ q623 _ (HeckeWeil.Money.payLeaf 0 3549184 q24)
           have q625 := HeckeWeil.Money.payLeft _ _ _ q620 _ (HeckeWeil.Money.payRight _ _ _ q621 _ q624)
           let q626 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + HeckeWeil.Money.scale 3549184 q17
           let q627 := HeckeWeil.Money.scale 3549184 q400
           let q628 := q132 + (HeckeWeil.Money.scale 3549184 q33 + q627)
           let q629 := HeckeWeil.Money.scale 3549184 q399
           let q630 := q629 + q300
           let q631 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + q630
           let q632 := q628 + q631
           let q633 := q626 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q632
           let q634 := q44 + q623
           have q635 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 14196736 14196736 q37)
           have q636 := HeckeWeil.Money.payLeft _ _ _ q620 _ (HeckeWeil.Money.payLeft _ _ _ q634 _ q635)
           let q637 := HeckeWeil.Money.scale 28393472 q37
           let q638 := q637 + HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q634
           let q639 := q638 + q620
           let q640 := q633 + q639
           have q641 := HeckeWeil.Money.payScale 3549184 4 (q633 + (q621 + q634 + q620)) q640 q37 (HeckeWeil.Money.payRight _ _ _ q633 _ q636)
           have q643 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
           have q644 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 q17) _ q643
           have q645 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) _ q644
           have q646 := HeckeWeil.Money.payLeft _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q632 _ q645)
           let q647 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1 + HeckeWeil.Money.scale 3549184 q17
           let q648 := q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q632
           let q649 := q648 + q639
           have q650 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827794055168 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q649 q640 1 q646
           have q651 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
           have q652 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log 1)) _ q651
           have q653 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q652)
           have q654 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827794055168 1 q649 (q647 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q632 + q639) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q639 _ q653)
           have q656 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q618 _ q167 _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ _ q617 _ (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 _)))
           have q657 := HeckeWeil.Money.payRight _ _ _ q648 _ (HeckeWeil.Money.payRight _ _ _ q638 _ q656)
           have q659 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 1207724732157924059508793742703112827776309248
             (Real.log 1)
           have q660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q659
           have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q660
           have q662 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q661)
           let q663 := q167 + (q617 + HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
           let q664 := q663 + (HeckeWeil.Money.scale 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           have q665 := HeckeWeil.Money.payLeft _ _ _ (q638 + q664) _ q662
           have q667 := HeckeWeil.Money.payLeaf 0 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           have q668 := HeckeWeil.Money.payLeft _ _ _ q634 _ (HeckeWeil.Money.payRight _ _ _ q637 _ q667)
           let q669 := q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1))) + q632
           have q670 := HeckeWeil.Money.payRight _ _ _ q669 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q668)
           let q671 := q637 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
           let q672 := q671 + q634
           have q673 := HeckeWeil.Money.payLeaf 49688576 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q674 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q673
           have q675 := HeckeWeil.Money.payRight _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q663 _ q674)
           let q676 := q672 + (q663 + (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)))))
           let q677 := q669 + q676
           have q678 := HeckeWeil.Money.payScale 14196736 1 (q669 + (q672 + q664)) q677 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q669 _ q675)
           have q679 := HeckeWeil.Money.payLeaf 14196736 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
           have q680 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q679
           have q681 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 63885312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q680
           have q682 := HeckeWeil.Money.payRight _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q663 _ q681)
           have q683 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q678 (HeckeWeil.Money.payRight _ _ _ q669 _ q682)
           have q687 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 28393472 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q688 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1)) _ q687
           have q689 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q688
           have q690 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q689)
           have q691 := HeckeWeil.Money.payScale 14196736 2 q677 (q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134
             (Real.log 1))) + q632 + q676) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q676 _ q690)
           have q692 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110637554134 14196736 (Real.log 1)
           have q693 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q692
           have q694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q693
           have q695 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q694)
           have q696 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q691 (HeckeWeil.Money.payLeft _ _ _ q676 _ q695)
           let q698 := q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1)))
           have q699 := HeckeWeil.Money.payRight _ _ _ q698 _ (@HeckeWeil.Money.payRight 3549184 _ q631 q628 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q630 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
           have q700 := HeckeWeil.Money.payLeaf 63885312 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q701 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q700
           have q702 := HeckeWeil.Money.payRight _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q663 _ q701)
           let q703 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + q630
           let q704 := q628 + q703
           let q705 := q698 + q704
           let q706 := q663 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q707 := q672 + q706
           let q708 := q705 + q707
           have q709 := HeckeWeil.Money.payScale 3549184 10 (q705 + q676) q708 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q705 _ q702)
           have q710 := HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))
           have q711 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q710
           have q712 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q711
           have q713 := HeckeWeil.Money.payRight _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q663 _ q712)
           have q714 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q709 (HeckeWeil.Money.payRight _ _ _ q705 _ q713)
           have q716 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242683113472 74532864 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q717 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1)) _ q716
           have q718 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q717
           have q719 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q718)
           have q720 := HeckeWeil.Money.payScale 3549184 21 q708 (q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870
             (Real.log 1))) + q704 + q707) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q707 _ q719)
           have q721 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110651750870 3549184 (Real.log 1)
           have q722 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q721
           have q723 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q722
           have q724 := HeckeWeil.Money.payLeft _ _ _ q704 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q723)
           have q725 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q720 (HeckeWeil.Money.payLeft _ _ _ q707 _ q724)
           have q728 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1) _ (HeckeWeil.Money.payLeaf 0 3549184 q17)
           have q729 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1))) _ q728
           have q730 := HeckeWeil.Money.payLeft _ _ _ (q132 + (q106 + q627) + q703) _ q729
           have q731 := HeckeWeil.Money.payLeft _ _ _ q703 _ (@HeckeWeil.Money.payRight 3549184 _ _ q132 q33 (@HeckeWeil.Money.payLeft 3549184 q106 _ q627 q33 (@HeckeWeil.Money.payLeaf 0 3549184 q33)))
           have q732 := HeckeWeil.Money.payRight _ _ _ (q647 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)))) _ q731
           have q733 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q707 _ q730) (HeckeWeil.Money.payLeft _ _ _ q707 _ q732)
           let q734 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808251904 1 + q115
           let q735 := q734 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242757646336
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)))
           have q736 := HeckeWeil.Money.payLeft _ _ _ (q106 + q627) _ (HeckeWeil.Money.payLeaf 3549184 3549184 q30)
           have q737 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q736)
           let q739 := HeckeWeil.Money.scale 7098368 q30
           have q740 := HeckeWeil.Money.payRight _ _ _ q739 _ (@HeckeWeil.Money.payRight 3549184 _ q627 q106 q400 (@HeckeWeil.Money.payLeaf 0 3549184 q400))
           have q741 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q740)
           let q742 := HeckeWeil.Money.scale 0 q400
           let q743 := q739 + (q106 + q742)
           have q744 := HeckeWeil.Money.payLeaf 0 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))
           have q745 := HeckeWeil.Money.payRight _ _ _ q743 _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q744)
           have q746 := HeckeWeil.Money.payLeft _ _ _ q707 _ (HeckeWeil.Money.payRight _ _ _ q735 _ q745)
           have q747 := HeckeWeil.Money.payLeft _ _ _ q300 _ (HeckeWeil.Money.payLeaf 3549184 3549184 q399)
           have q748 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q747
           have q749 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payRight _ _ _ q743 _ q748)
           have q750 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q746 (HeckeWeil.Money.payLeft _ _ _ q707 _ q749)
           have q752 := HeckeWeil.Money.payRight _ _ _ q671 _ (@HeckeWeil.Money.payRight 3549184 _ q623 q44 q21 (@HeckeWeil.Money.payLeft 3549184 q211 q622 _ q21 (@HeckeWeil.Money.payLeaf 0 3549184 q21)))
           let q753 := HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 7098368 q399 + q300)
           let q754 := q735 + (q743 + q753)
           have q755 := HeckeWeil.Money.payRight _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q706 _ q752)
           have q756 := HeckeWeil.Money.payLeft _ _ _ (q211 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 3549184 q24)
           have q757 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q671 _ q756)
           have q758 := HeckeWeil.Money.payLeft _ _ _ q753 _ (@HeckeWeil.Money.payRight 3549184 _ _ q739 q33 (@HeckeWeil.Money.payLeft 3549184 q106 _ q742 q33 (@HeckeWeil.Money.payLeaf 0 3549184 q33)))
           let q759 := HeckeWeil.Money.scale 3549184 q24
           let q760 := q759 + (q211 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))))
           have q761 := HeckeWeil.Money.payLeft _ _ _ (q671 + q760 + q706) _ (HeckeWeil.Money.payRight _ _ _ q735 _ q758)
           have q762 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q754 _ q757) q761
           let q766 := HeckeWeil.Money.scale 3549184 q33 + q742
           let q767 := q739 + q766
           let q768 := q735 + (q767 + q753)
           have q769 := HeckeWeil.Money.payRight _ _ _ q768 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q706 q37 (@HeckeWeil.Money.payLeft 14196736 _ q671 q760 q37 (@HeckeWeil.Money.payLeft 14196736 q49 q637 _ q37
             (HeckeWeil.Money.payLeaf 14196736 14196736 q37))))
           have q770 := HeckeWeil.Money.payRight _ _ _ q768 _ (@HeckeWeil.Money.payLeft 14196736 _ _ q706 _ (@HeckeWeil.Money.payLeft 14196736 _ q621 q760 _ (@HeckeWeil.Money.payRight 14196736 _ _ q49 _ q667)))
           have q771 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 14196736 q35
           have q772 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 q399) _ q771
           have q773 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q772
           have q774 := HeckeWeil.Money.payRight _ _ _ q735 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q773)
           let q775 := q621 + q760
           have q776 := HeckeWeil.Money.payLeft _ _ _ (q775 + q706) _ q774
           have q778 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 1207724732157924059508793742703112827794055168
             (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q779 := HeckeWeil.Money.payRight _ _ _ q759 _ (HeckeWeil.Money.payRight _ _ _ q211 _ q778)
           let q780 := q129 + HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 (Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
           have q781 := HeckeWeil.Money.payLeft _ _ _ (q167 + q780 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))))) _ (HeckeWeil.Money.payRight _ _ _ q621 _ q779)
           let q782 := HeckeWeil.Money.scale 1207724732157924059508793742703112827822448640 q35
           let q783 := q767 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (HeckeWeil.Money.scale 7098368 q399 + q782))
           let q784 := q735 + q783
           have q785 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q780 _ q167 q13
             (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q129 q617 _ q13 (@HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827794055168 q13)))
           have q786 := HeckeWeil.Money.payRight _ _ _ q784 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q785)
           have q787 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q784 _ q781) q786
           let q788 := q621 + (q759 + (q211 + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q789 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q167 _ q780 q11
             (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 q11))
           have q790 := HeckeWeil.Money.payRight _ _ _ q784 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q789)
           have q792 := HeckeWeil.Money.payLeaf 102926336 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1)) _ q792
           have q794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q793
           have q795 := HeckeWeil.Money.payLeft _ _ _ q783 _ (HeckeWeil.Money.payRight _ _ _ q734 _ q794)
           let q796 := HeckeWeil.Money.scale 2415449464315848119017587485406225655588110336 q11
           let q797 := q788 + (q796 + q780 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184
             (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))))
           let q798 := q734 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054
             (Real.log 1))) + q783 + q797
           have q799 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242634240000000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472 10000 q798 (q784 + q797) (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q797 _ q795)
           have q800 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1
           have q801 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 (Real.log 1))) _
             (HeckeWeil.Money.payLeft _ _ _ q115 _ q800)
           have q802 := HeckeWeil.Money.payLeft _ _ _ q797 _ (HeckeWeil.Money.payLeft _ _ _ q783 _ q801)
           let q803 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + q115
           let q804 := q803 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 (Real.log 1)))
           let q805 := q804 + q783
           have q806 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242634240000000000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472 6932 q798 (q805 + q797) 1 q802
           have q807 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ q780 q796 _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ _ q129 _ (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 _)))
           have q808 := HeckeWeil.Money.payRight _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q807)
           have q809 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 _ q618 q796 q13
             (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827794055168 q129 q617 _ q13 (@HeckeWeil.Money.payLeaf 0 1207724732157924059508793742703112827794055168 q13)))
           have q810 := HeckeWeil.Money.payRight _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q788 _ q809)
           have q811 := HeckeWeil.Money.payLeft _ _ _ q782 _ (HeckeWeil.Money.payLeaf 3549184 3549184 q399)
           have q812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _ q811
           have q813 := HeckeWeil.Money.payRight _ _ _ q804 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q812)
           let q814 := q796 + q618 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           have q815 := HeckeWeil.Money.payLeft _ _ _ (q788 + q814) _ q813
           have q816 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 3549184 q21)
           have q817 := HeckeWeil.Money.payRight _ _ _ q621 _ (HeckeWeil.Money.payRight _ _ _ q759 _ q816)
           let q818 := q767 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (q629 + q782))
           let q819 := q804 + q818
           have q820 := HeckeWeil.Money.payRight _ _ _ q819 _ (HeckeWeil.Money.payLeft _ _ _ q814 _ q817)
           have q824 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718 (Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)))
           have q825 := HeckeWeil.Money.payRight _ _ _ q759 _ (HeckeWeil.Money.payRight _ _ _ q622 _ q824)
           have q826 := HeckeWeil.Money.payLeft _ _ _ q814 _ (HeckeWeil.Money.payRight _ _ _ q621 _ q825)
           have q827 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999848361204734578849375315672666755324110655300054 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999845945755270263001256298085181349098455067189718
             (Real.log 1)
           have q828 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102926336 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q827
           have q829 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q828
           have q830 := HeckeWeil.Money.payLeft _ _ _ q818 _ (HeckeWeil.Money.payRight _ _ _ q803 _ q829)
           let q831 := q621 + (q759 + (q622 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
           have q832 := HeckeWeil.Money.payLeft _ _ _ (q831 + q814) _ q830
           have q834 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827794055168 1207724732157924059508793742703112827794055168 q11
           have q835 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log
             (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q834)
           let q836 := q803 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 102926336 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1)))
           have q837 := HeckeWeil.Money.payRight _ _ _ (q836 + q818) _ (HeckeWeil.Money.payRight _ _ _ q831 _ q835)
           have q838 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827794055168 q782 _ q629 q35 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827822448640 1207724732157924059508793742703112827794055168 q35))
           have q839 := HeckeWeil.Money.payRight _ _ _ q836 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q838)
           let q840 := q619 + (HeckeWeil.Money.scale 99377152 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0))))
           let q841 := q831 + q840
           have q843 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0))) _
             (@HeckeWeil.Money.payRight 1207724732157924059508793742703112827808251904 q300 _ q629 q35 (@HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808251904 1207724732157924059508793742703112827808251904 q35))
           let q844 := HeckeWeil.Money.scale 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1 + q115 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1)))
           have q845 := HeckeWeil.Money.payRight _ _ _ q844 _ (HeckeWeil.Money.payRight _ _ _ q767 _ q843)
           let q846 := q767 + (HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) + (q629 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q35))
           have q847 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128277940551680000000000000000000000000000000000000000000000000000001207724732157924059508793742703112827808251904 1207724732157924059508793742703112827808251904 1
           have q848 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772 (Real.log 1))) _
             (HeckeWeil.Money.payLeft _ _ _ q115 _ q847)
           have q849 := HeckeWeil.Money.payLeft _ _ _ q841 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q848)
           have q850 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q841 _ q845) q849
           have q851 := HeckeWeil.Money.payLeaf 102926336 154588765716214279617125599065998441959456243712 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q852 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772
             (Real.log 1)) _ q851
           have q853 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q852
           have q854 := HeckeWeil.Money.payLeft _ _ _ q846 _ (HeckeWeil.Money.payRight _ _ _ q803 _ q853)
           let q855 := q836 + q846 + q841
           have q856 := HeckeWeil.Money.payScale 1207724732157924059508793742703112827808251904 128 q855 (q803 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 34844914372704098658649559801013064852684799999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565722489772
             (Real.log 1))) + q846 + q841) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q841 _ q854)
           have q857 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q850 (HeckeWeil.Money.payNeg _ _ _ _ q856)
           let q858 := q767 + q631
           have q859 := HeckeWeil.Money.payScale 3549184 340282366920938463463374607431768211456 (q844 + q858 + q841) q855 q313 q857
           have q860 := HeckeWeil.Money.payLeft _ _ _ q841 _ (@HeckeWeil.Money.payLeft 3549184 q844 _ q858 q17 (@HeckeWeil.Money.payLeft 3549184 _ q626 _ q17 (@HeckeWeil.Money.payRight 3549184 q115 _ _ q17
             (HeckeWeil.Money.payLeaf 0 3549184 q17))))
           have q862 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)
           have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q862
           have q864 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q863
           have q865 := HeckeWeil.Money.payLeft _ _ _ q858 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q864)
           have q866 := HeckeWeil.Money.payLeaf 154588765716214279617125599065998441959559170048 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
           have q867 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q866
           have q868 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q867
           have q869 := HeckeWeil.Money.payLeft _ _ _ q858 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q868)
           let q870 := q626 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242420414934
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)))
           let q871 := q870 + q858
           have q872 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 1
             (q626 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 154588765716214279617125599065998441959559170048 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1))) + q858 + q841) (q871 + q841) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q841 _ q869)
           have q873 := HeckeWeil.Money.payRight _ _ _ q621 _
             (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _ q623 q759 _
             (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _ _ q622 _
             (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886 _)))
           have q874 := HeckeWeil.Money.payRight _ _ _ q871 _ (HeckeWeil.Money.payLeft _ _ _ q840 _ q873)
           let q876 := q621 + (q759 + q623)
           let q877 := q876 + q840
           have q878 := HeckeWeil.Money.payLeft _ _ _ q877 _ (@HeckeWeil.Money.payRight 3549184 _ q858 q870 q30 (@HeckeWeil.Money.payLeft 3549184 _ q767 q631 q30 (@HeckeWeil.Money.payLeft 3549184 q132 q739 q766 q30
             (HeckeWeil.Money.payLeaf 3549184 3549184 q30))))
           have q879 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242420414934 3549184 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q880 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q879
           have q881 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q880
           let q882 := q132 + q766 + q631
           have q883 := HeckeWeil.Money.payLeft _ _ _ q882 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q881)
           let q884 := q626 + (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242423964118
             (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)))
           have q885 := HeckeWeil.Money.payScale 3549184 1 (q870 + q882 + q877) (q884 + q882 + q877) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q877 _ q883)
           have q886 := HeckeWeil.Money.payLeft _ _ _ q631 _ (@HeckeWeil.Money.payRight 3549184 q766 _ q132 q400 (@HeckeWeil.Money.payRight 3549184 q742 q627 _ q400 (@HeckeWeil.Money.payLeaf 0 3549184 q400)))
           have q887 := HeckeWeil.Money.payLeft _ _ _ q877 _ (HeckeWeil.Money.payRight _ _ _ q884 _ q886)
           have q889 := HeckeWeil.Money.payLeaf 49688576 49688576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
           have q890 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 3549184 (Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0))) _ q889
           have q891 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payRight _ _ _ q619 _ q890)
           let q892 := q884 + q632
           let q893 := q876 + q620
           let q894 := q892 + q893
           have q895 := HeckeWeil.Money.payScale 12131 4096 q894 (q892 + q877) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q892 _ q891)
           have q896 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426342400000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242423964118 230755882 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0))
           have q897 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426342399999999999999999999999999999999999999999999999999999999847153480002420925315806878924052211282861244886
             (Real.log 1)) _ q896
           have q898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827794055168
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q897
           have q899 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q626 _ q898)
           have q900 := HeckeWeil.Money.payScale 12131 19022 q894 (q633 + q893) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q893 _ q899)
           have q905 := fun (q595 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
             (q596 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q313 ≤ q17) (q597 : q11 ≤ q35) (q598 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q599 : q11 = Real.log (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + q13) (q600 : q37 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q35) (q601 : q21 = q398) (q602 : q399 ≤ q21) (q603 : q400 = q401) (q604 : q30 = q402) (q605 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q13) (q606 : HeckeWeil.Money.scale 4096 (Real.log
             (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q607 : Real.log (HeckeWeil.Money.NormLemma.qp 2097151 0) = HeckeWeil.Money.scale 21 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q608 : Real.log (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
             (HeckeWeil.Money.NormLemma.qp 2097151 0)) (q609 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q610 : Real.log
             (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q611 : HeckeWeil.Money.scale 10000 (Real.log
             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q612 : Real.log 1 = 0) (q613 : Real.log (Real.exp
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             (q614 : HeckeWeil.Money.scale 1
             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
             (q615 : q24 = q403) => have q642 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q633 _ q625) q641 (HeckeWeil.Money.weakenEq _ _ q615) :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q650 q654
             (@HeckeWeil.Money.flipEq _ _ q614) :); have q658 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q639 _ q653) q657 (@HeckeWeil.Money.flipEq _ _ q613) :); have q666 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (@HeckeWeil.Money.payZero 1207724732157924059508793742703112827776309248 _) q665 (HeckeWeil.Money.flipEq _ _ q612) :); have q684 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q670 q683 (@HeckeWeil.Money.weakenEq _ _ q610) :);
             have q685 := (HeckeWeil.Money.stepLL _ _ _ q658 (HeckeWeil.Money.stepLL _ _ _ q666 q684) :); have q686 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q642 q655) q685 :);
             have q697 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q669 _ q682) q696 (@HeckeWeil.Money.weakenEq _ _ q609) :); have q715 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payLeft _ _ _ q676 _ q699) q714 (@HeckeWeil.Money.weakenEq _ _ q608) :); have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q705 _ q713) q725
             (@HeckeWeil.Money.weakenEq _ _ q607) :); have q727 := (HeckeWeil.Money.stepLL _ _ _ q697 (HeckeWeil.Money.stepLL _ _ _ q715 q726) :); have q738 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q733
             (HeckeWeil.Money.payLeft _ _ _ q707 _ q737) (HeckeWeil.Money.flipEq _ _ q604) :); have q751 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q707 _ q741) q750 (HeckeWeil.Money.weakenEq _ _ q603) :);
             have q763 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q755 q762 (HeckeWeil.Money.weakenEq _ _ q601) :); have q764 := (HeckeWeil.Money.stepLL _ _ _ q738 (HeckeWeil.Money.stepLL _ _ _ q751 q763) :);
             have q765 := (HeckeWeil.Money.stepLL _ _ _ q686 (HeckeWeil.Money.stepLL _ _ _ q727 q764) :); have q777 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q769 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q770 q776)
             (@HeckeWeil.Money.weakenEq q37 _ q600) :); have q791 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q787 q790 (@HeckeWeil.Money.flipEq q11 _ q599) :); have q821 := (HeckeWeil.Money.stepLL _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q808 q810 q605) (HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q820 q602) :); have q822 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q799 q806 q611) q821 :);
             have q823 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q777 q791) q822 :); have q833 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q819 _ q826) q832 q598 :);
             have q842 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q837 (HeckeWeil.Money.payLeft _ _ _ q841 _ q839) q597 :); have q861 := (HeckeWeil.Money.stepLL _ _ _ q842 (HeckeWeil.Money.payLe _ _ _ _ _ _ q859 q860 q596) :);
             have q875 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q841 _ q865) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q872 q874) q595 :); have q904 := (fun (q616 : q30 ≤ q445) =>
             have q888 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q878 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q885 q887) q616 :); have q901 := (HeckeWeil.Money.stepLL _ _ _ q888 (HeckeWeil.Money.payLe _ _ _ _ _ _ q895 q900 q606) :);
             have q902 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q833 q861) (HeckeWeil.Money.stepTL _ _ _ q875 q901) :); have q903 := (HeckeWeil.Money.stepLT _ _ _ q765 (HeckeWeil.Money.stepTT _ _ _ q823 q902) :);
             (HeckeWeil.Money.crash _ q903 :) :); (HeckeWeil.Money.refuteLe _ _ q904 :)
           have q917 := fun (q906 : q330 = q330) (q907 : q29 < q330) (q908 : q8 ≤ q20) (q909 : q357 < q29) => have q911 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q358 q330
             (@HeckeWeil.Money.payLeft 2 _ q348 _ q330 (@HeckeWeil.Money.payLeaf 0 2 q330))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q339 q342) (HeckeWeil.Money.weakenEq _ _ q906) :); have q912 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q345
             (@HeckeWeil.Money.payRight 2 _ _ _ q330 (@HeckeWeil.Money.payLeft 2 _ q348 _ q330 (@HeckeWeil.Money.payLeaf 0 2 q330))) q907 :); have q916 := (fun (q910 : q336 < q29) => have q913 := (HeckeWeil.Money.stepTT _ _ _
             (@HeckeWeil.Money.payLt 0 _ _ _ q357 q29 (@HeckeWeil.Money.payScale 1 2 _ _ q329 (@HeckeWeil.Money.payLeft 2 q358 q347 _ q329 q338)) (@HeckeWeil.Money.payRight 1 _ _ q358 q29 (HeckeWeil.Money.payRight _ _ _ q348 _ q354)) q909)
             (@HeckeWeil.Money.payLt 0 _ _ _ q336 q29 q360 q361 q910) :); have q914 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ q8 q20 (@HeckeWeil.Money.payLeft 2 q347 _ _ q8 q341) q350 q908) q913 :);
             have q915 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q911 q912) q914 :); (HeckeWeil.Money.crash _ q915 :) :); (HeckeWeil.Money.refuteLt _ _ q916 :)
           have q918 := HeckeWeil.Money.protectCut _ q569 (HeckeWeil.Money.protectCut _ q594) (HeckeWeil.Money.protectCut _ q905) (HeckeWeil.Money.protectCut _ q917)
           have q919 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q124 (r_eq u))
           have q920 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q120 q125) q919
           have q921 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
           have q922 := HeckeWeil.Money.LogConst.splitLog 2097151 1 21 0 rfl
           have q923 := HeckeWeil.Money.LogConst.splitLog 199999999999999999999 24 10 2097151 rfl
           have q924 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q9)
           have q925 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
           have q934 := fun (q1 : ¬(C0 - -C0) * q2 + q8 ≤ q6 * X u) => have q383 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q382 q1) :); have q926 := (HeckeWeil.Money.protectCut _ q442 q918
             (HeckeWeil.Money.DB.mulLogP _ _ q217) (HeckeWeil.Money.protectCut _ q184 q201) q264 q200 q284 (HeckeWeil.Money.DB.mulLogP _ _ q126) q126 q920 (HeckeWeil.Money.DB.rpLog _ _ _ q198 q199) (@HeckeWeil.Money.DB.logPosLe _ q9
             (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q161 (t_big u))) q921 q922 q923 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
             (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper Real.log_one q924 (HeckeWeil.Money.Translate.yes _ _ q391 q396) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q2 _ q2 q20
             (HeckeWeil.Money.NormLemma.rr q2) q390) low) q383 (@Real.log_exp _) q925 (HeckeWeil.Money.DB.powLog q18 4) (HeckeWeil.Money.DB.mulScale 99 0 q17) (HeckeWeil.Money.NormLemma.rr q330) :);
             have q927 := (HeckeWeil.Money.protectCut _ q365 (HeckeWeil.Money.NormLemma.rr q330) q383 (HeckeWeil.Money.Translate.yes _ _ q391 q396) q126 q926 :); have q928 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
             (HeckeWeil.Money.Bridge.right q29) _ q336 _ (@HeckeWeil.Money.Bridge.dyadic _ q20 q21 (@HeckeWeil.Money.Bridge.right q20) 1) q126 q927 :); have q929 := (HeckeWeil.Money.payLe _ _ _ _ _ _
             (HeckeWeil.Money.payLeft _ _ _ q292 _ q319) q327 q928 :); have q930 := (HeckeWeil.Money.stepLL _ _ _ q929 (@HeckeWeil.Money.payLe 1733 _ q558 _ _ _ q559 q563 q921) :); have q931 := (HeckeWeil.Money.stepLL _ _ _
             (HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q315 q316) q930 :); have q932 := (HeckeWeil.Money.stepTT _ _ _ q266 (HeckeWeil.Money.stepTL _ _ _ q295 q931) :); have q933 := (HeckeWeil.Money.stepLT _ _ _
             (HeckeWeil.Money.stepLL _ _ _ q77 q205) q932 :); (HeckeWeil.Money.crash _ q933 :)
           exact Classical.byContradiction q934))

end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
