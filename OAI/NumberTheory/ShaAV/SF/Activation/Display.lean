-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Canvas
public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
public import OAI.NumberTheory.ShaFiniteness.FS.Transport

/- Modified from ShaFiniteness.Activation.Display; see also credits in ShaFiniteness. -/

/-!
# The seed in the activation slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma exposes_raw (x : c.S.State) :
    c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine FS.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]; exact c.S.good _
  · rw [c.S.cut_rawFlag]; exact c.cut_show ..

lemma exposes_f {α : Type} (r : TapeBits → α) :
    c.S.Exposes c.slot (c.S.raw.f u.base r) (c.showFlag (c.S.meter.f u.base r)) := by
  have e : c.S.raw.f u.base r = c.S.rawFlag (c.S.meter.f u.base r) := by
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

variable {c} {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
variable {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : Arch.SeedV c.S.tape c.S.raw J w c.l y) (h : c.S.Exposes c.slot y Y)
include p h

private lemma pair_dummy [PriceTheory] (T : c.Tensor) :
    pair (clip y (-C0) C0) (c.S.raw.f u.base c.l.dummy) = 0 := by
  apply (mul_eq_zero.mp (show c.slot.val.width * _ = 0 from ?_)).resolve_left
    c.slot.val.width_pos.ne'
  rw [← (h.clip ..).pairwise (c.exposes_f _)]
  refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_)
    (.ch (c.S.meter.ch_f _ c.l.dummy.balanced c.l.dummy.dep))
  rw [cut_clip]
  split_ifs
  · exact .top
  · rw [h.shows]
    exact uncolored_recipe T c.l.dummy_disjoint_y.symm (p.recipe_Y t)
  · exact .bot

open Classical in
private lemma pair_perm [PriceTheory] (T : c.Tensor) (σ : d.script.Br) :
    (if σ ∈ d.arena.active then (1 : ℝ) else 0) ≤
      pair (warp (c.S.tape.act (Op.gate (permV d c.l σ))) (clip y (-C0) C0))
        (c.S.raw.f u.base c.l.y) := by
  have eq (r : Reg u.Γ) (hk : ∀ x z, r x = r z ↔
      c.l.y (permV d c.l σ x) = c.l.y (permV d c.l σ z)) :
      warp (c.S.tape.act (Op.gate (permV d c.l σ))) (c.S.raw.f u.base r) =
      c.S.raw.f u.base c.l.y := by
    rw [← (c.S.calibrated T.tensor).act]
    exact c.S.raw.act_f _ _ r.balanced c.l.y.balanced hk
  split
  · rename_i ha
    rw [← eq c.l.y (by simp [permV, ha]), pair_warp]
    exact p.correlation
  · rename_i ha
    rw [← eq c.l.dummy (by simp [permV, ha]), pair_warp, pair_dummy p h T]

/-- Even routing to dummy on inactive branches, we get enough pairing. -/
lemma correlation [PriceTheory] (T : c.Tensor) :
    (actSlot c.q).width / u.Y ≤
      pair (c.P.route (permV d c.l) (clip Y (-C0) C0)) (c.showFlag (c.S.meter.f u.base c.l.y)) := by
  classical
  rw [(c.transported_route (h.clip ..) _).pair_eq (c.exposes_f _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _ => pair_perm p h T σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have n : (Nat.card d.script.Br : ℝ) ≤ u.Y * (d.arena.active.card : ℝ) := d.arena.active_many
  rw [Nat.card_eq_fintype_card, d.script.card_br] at n
  change c.slot.val.width / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                               have q3 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                 (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                 (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                               have q4 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q3
                                               have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (@HeckeWeil.Money.NormLemma.ti1' _)
                                               have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q5
                                               have q7 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q6) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
                                               have q8 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q7 (y_big u))
                                               have q10 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast u.Y))) => HeckeWeil.Money.badPair _ _ q8 (HeckeWeil.Money.refuteLt _ _ q1)
                                               exact Classical.byContradiction q10)) d.script.g_pos, mul_assoc,
    mul_comm _ (u.Y : ℝ)]
  exact mul_le_mul_of_nonneg_left n c.slot.val.width_pos.le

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
     have q3 := @Tape.fullR (ActDataV.script d) c.S.toSquare (Square.tape c.S.toSquare)
     have q4 := @instFThOfFlagTheory (Tape.Cut (Square.tape c.S.toSquare)) qi2
     let q5 := size y ^ 2
     let q6 := HeckeWeil.Money.scale 40960000 (Real.log (size y))
     have q7 := HeckeWeil.Money.payLeft _ _ _ q6 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log q5))
     have q8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q7
     have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q8
     let q10 := q5 * q2
     let q11 := Real.log q10
     let q12 := HeckeWeil.Money.scale 20480000 q11
     let q13 := Real.log q2
     let q14 := HeckeWeil.Money.scale 20480000 q13
     let q15 := HeckeWeil.Money.NormLemma.qp 0 9 * q10
     let q16 := Real.log q15
     let q17 := q12 + (q14 + HeckeWeil.Money.scale 20480000 q16)
     let q18 := q17 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q19 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (size y))
     let q20 := HeckeWeil.Money.scale 0 (Real.log q5)
     have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q20 _ q19)
     have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q21
     let q23 := HeckeWeil.Money.scale 81920000 (Real.log (size y))
     let q24 := q20 + q23
     let q25 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q24
     let q26 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25
     have q27 := HeckeWeil.Money.payScale 20480000 2 (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000
       (Real.log 1) + (q20 + q6)) + q18) (q26 + q18) (Real.log (size y)) (HeckeWeil.Money.payLeft _ _ _ q18 _ q22)
     have q28 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (size y) 2)
     have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q9) q27 q28
     have q30 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
     have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q30
     have q32 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q31) (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
     have q33 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
     have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q33
     have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187690200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q24)) _
       (HeckeWeil.Money.payRight _ _ _ q17 _ q34)
     have q36 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
     have q37 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q36
     have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q37
     have q39 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q38)
     have q40 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q26 _ _ q31) (HeckeWeil.Money.payNeg _ _ _ _ q39)
     have q41 := HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q40 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 9))
     have q42 := HeckeWeil.Money.payLeaf 187669720000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q42
     let q44 := q17 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q45 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q43)
     let q46 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25
     have q47 := HeckeWeil.Money.payScale 20480000 1 (q46 + q44) (q26 + q44) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q45
     have q48 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q48
     have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q49
     have q51 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q50)
     have q52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q36
     have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q52
     have q54 := HeckeWeil.Money.payRight _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q17 _ q53)
     have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q47 q51) q54 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9 1 1 4 rfl))
     have q56 := HeckeWeil.Money.payRight _ _ _ q14 _ (HeckeWeil.Money.payLeaf 0 20480000 q16)
     have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q12 _ q56)
     let q58 := HeckeWeil.Money.scale 0 q16
     let q59 := q14 + q58
     have q60 := HeckeWeil.Money.payLeft 20480000 q12 (HeckeWeil.Money.scale 40960000 q11) q59 q11 (HeckeWeil.Money.payLeaf 20480000 20480000 q11)
     have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q60
     have q62 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ q46 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ q33))) (HeckeWeil.Money.payRight _ _ _ q46 _ q61)
     have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q64 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
     have q65 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q66 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q67 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q68 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q66 q67
     have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q65 q68)
     have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q69) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q71 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q70
     have q72 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q73 := HeckeWeil.Money.NormLemma.tr _ _ _ q64 (HeckeWeil.Money.NormLemma.tr _ _ _ q71 q72)
     have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q73
     have q75 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q74
     have q76 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
     have q77 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (size y)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ q77 (HeckeWeil.Money.NormLemma.rpnat (size y) 1)
     have q79 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (size y) 2) q78
     have q80 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76) q79
     have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ q80 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.tiass _ q2 q5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q10 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm q2 q5)))
     have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ q81 (HeckeWeil.Money.NormLemma.rr q2)
     have q89 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log q5))
     have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q89
     have q91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q90
     have q92 := HeckeWeil.Money.payLeft _ _ _ (q12 + q59 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q91
     have q93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 20480000 q59 _ q12 q13 (@HeckeWeil.Money.payLeft 20480000 q14 _ q58 q13 (@HeckeWeil.Money.payLeaf 20480000 20480000 q13)))
     let q94 := HeckeWeil.Money.scale 20480000 (Real.log q5)
     let q95 := HeckeWeil.Money.scale 20480000 (Real.log 1) + (q94 + q23)
     let q96 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95
     have q97 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 (HeckeWeil.Money.payRight _ _ _ q96 _ q93)
     have q102 := fun (q98 : 0 < q15) => have q101 := (fun (q99 : q10 ≤ 0) => have q100 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 9 q10) q99 :); (HeckeWeil.Money.absurdLe _ _ q100 q98 :) :);
       (HeckeWeil.Money.refuteLe _ _ q101 :)
     have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 130059688244 1)
     let q106 := q12 + (HeckeWeil.Money.scale 40960000 q13 + q58)
     let q107 := q106 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q108 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q105)
     let q109 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 187669720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95 + q107
     have q110 := HeckeWeil.Money.payScale 18764924 6931 q109 (q96 + q107) 1 q108
     have q111 := HeckeWeil.Money.payLeaf 187669720000 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q111
     have q113 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q112)
     let q114 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 375318960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95 + q107
     have q115 := HeckeWeil.Money.payScale 18764924 10000 q109 q114 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q113
     have q116 := HeckeWeil.Money.payLt _ _ _ _ _ _ q110 q115 HeckeWeil.Money.LogConst.lower
     have q117 := HeckeWeil.Money.payLeaf 187696790000 187622170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q117
     have q119 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q118)
     let q120 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 187696790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95 + q107
     have q121 := HeckeWeil.Money.payScale 18762217 10000 q120 q114 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q119
     let q122 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187696790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95 + q107
     have q123 := HeckeWeil.Money.payScale 18762217 6932 q120 q122 1 (@HeckeWeil.Money.payLeft 130059688244 _ _ q107 _ (@HeckeWeil.Money.payLeft 130059688244 _ _ q95 _ (@HeckeWeil.Money.payLeft 130059688244 _ _ _ _
       (HeckeWeil.Money.payLeaf 0 130059688244 1))))
     have q124 := HeckeWeil.Money.payLt _ _ _ _ _ _ q121 q123 HeckeWeil.Money.LogConst.upper
     have q126 := HeckeWeil.Money.payLeaf 187649240000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q126
     have q128 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q127)
     let q129 := HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95
     let q130 := q129 + q107
     have q131 := HeckeWeil.Money.payScale 5000 9510 q130 q122 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q128
     have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q48
     have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ q132
     have q134 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q133)
     have q135 := HeckeWeil.Money.payScale 5000 4096 q130 (q129 + (q106 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q134
     have q136 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have q137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (@HeckeWeil.Money.payRight 20480000 q59 _ q12 q13 (@HeckeWeil.Money.payLeft 20480000 q14 _ q58 q13 (@HeckeWeil.Money.payLeaf 20480000 20480000 q13)))
     have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q94 _ q19)
     have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1 + HeckeWeil.Money.scale 187649240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q140
     have q142 := HeckeWeil.Money.payLeaf 187649240000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 130059688244 1) _ q142
     have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1) + (q94 + q6)) _ q143
     have q150 := fun (q145 : 0 < q5) (q146 : 0 ≤ size y) => have q149 := (fun (q147 : size y ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q146 q147) q145 :); (HeckeWeil.Money.refuteLe _ _ q149 :)
     have q156 := fun (q151 : 0 < q10) (q152 : 0 ≤ q2) => have q155 := (fun (q153 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q153 q152) q151 :); (HeckeWeil.Money.refuteLe _ _ q155 :)
     have q158 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (size y)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q163 := fun (q1 : ¬q2 * OfScientific.ofScientific 1 true 1 * size y ^ 2 ≤ q2) => have q83 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q82 q1) :); have q84 := (HeckeWeil.Money.stepTL _ _ _ (scale_pos c.q)
       (HeckeWeil.Money.relax _ _ q83) :); have q85 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q84) :); have q86 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q46 _ q57) q62 q85 :);
       have q87 := (HeckeWeil.Money.stepLL _ _ _ q41 (HeckeWeil.Money.stepLL _ _ _ q55 q86) :); have q88 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q29 q32) q87 :); have q103 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.protectCut _ q102 q84) :); have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q46 _ q61) q97 (HeckeWeil.Money.weakenEq _ _ q103) :); have q125 := (HeckeWeil.Money.stepLT _ _ _ q104
       (HeckeWeil.Money.stepTT _ _ _ q116 q124) :); have q138 := (HeckeWeil.Money.DB.logPosLt _ _ (scale_pos c.q) q83 :); have q139 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q137)
       (@HeckeWeil.Money.payRight 20480000 _ q18 q129 q16 (@HeckeWeil.Money.payLeft 20480000 _ q17 _ q16 (HeckeWeil.Money.payRight _ _ _ q12 _ q56))) q138 :); have q157 := (HeckeWeil.Money.protectCut _ q156
       (HeckeWeil.Money.protectCut _ q102 q84) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q159 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q150 q157 qi3) (HeckeWeil.Money.Translate.yes _ _ q158 this) :);
       have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q141) (HeckeWeil.Money.payLeft _ _ _ q18 _ q144) q159 :); have q161 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q131 q135 q136) (HeckeWeil.Money.stepTL _ _ _ q139 q160) :); have q162 := (HeckeWeil.Money.stepLT _ _ _ q88 (HeckeWeil.Money.stepTT _ _ _ q125 q161) :); (HeckeWeil.Money.crash _ q162 :)
     exact Classical.byContradiction q163)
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
    refine (c.slot_sum_le (C := (Arch.fogV u)^2) (fun σ => ?_)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1 qi2 _
                                                                           let q2 := scale c.q
                                                                           let q4 := Real.log (Nat.cast (Param.r u.base))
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
                                                                           let q37 := HeckeWeil.Money.scale 20480000 q34
                                                                           have q38 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q35)
                                                                           let q39 := Real.log q27
                                                                           let q40 := HeckeWeil.Money.scale 20480000 q39
                                                                           let q41 := HeckeWeil.Money.scale 20480000 q13
                                                                           let q42 := q40 + q41
                                                                           let q43 := Real.log q5
                                                                           let q44 := HeckeWeil.Money.scale 4096000 q43
                                                                           let q45 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q44
                                                                           let q46 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45
                                                                           have q47 := HeckeWeil.Money.payRight _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q38)
                                                                           let q48 := HeckeWeil.Money.scale 40960000 q31
                                                                           let q49 := HeckeWeil.Money.scale 40960000 q29
                                                                           let q50 := HeckeWeil.Money.scale 20480000 q11
                                                                           let q51 := HeckeWeil.Money.scale 20480000 q12 + q50
                                                                           let q52 := q48 + q49 + q51
                                                                           let q53 := HeckeWeil.Money.scale 20480000 q16
                                                                           let q54 := q53 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)) + (HeckeWeil.Money.scale 20480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))
                                                                           let q55 := q52 + q54
                                                                           have q56 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q47)
                                                                           let q57 := HeckeWeil.Money.scale 40960000 q35
                                                                           have q58 := HeckeWeil.Money.payRight _ _ _ q57 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q34)
                                                                           have q59 := HeckeWeil.Money.payRight _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q58)
                                                                           have q61 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payLeaf 0 40960000 q29)
                                                                           have q62 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q61)
                                                                           let q63 := HeckeWeil.Money.scale 40960000 q34
                                                                           let q64 := q57 + q63
                                                                           let q65 := q64 + q42
                                                                           let q66 := q46 + q65
                                                                           let q67 := HeckeWeil.Money.scale 0 q29
                                                                           have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payLeaf 0 40960000 q31)
                                                                           have q69 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q68)
                                                                           have q70 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q66 _ q69)
                                                                           let q72 := HeckeWeil.Money.scale 0 q31
                                                                           let q73 := q72 + q67
                                                                           have q74 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q50 q12 (@HeckeWeil.Money.payLeaf 0 20480000 q12))
                                                                           have q75 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q74)
                                                                           have q76 := HeckeWeil.Money.payRight _ _ _ q72 _ (HeckeWeil.Money.payLeaf 0 40960000 q29)
                                                                           let q77 := HeckeWeil.Money.scale 0 q12 + q50
                                                                           have q78 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q76)
                                                                           let q79 := q72 + q49
                                                                           let q80 := q79 + q77
                                                                           let q81 := q80 + q54
                                                                           have q82 := HeckeWeil.Money.payScale 20480000 2 (q66 + (q73 + q77 + q54)) (q66 + q81) q29 (HeckeWeil.Money.payRight _ _ _ q66 _ q78)
                                                                           have q85 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
                                                                           have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q85
                                                                           have q87 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q86)
                                                                           have q89 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                           have q90 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0))) _ (HeckeWeil.Money.payRight _ _ _ q53 _ q89)
                                                                           have q91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471583960000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 0 (Real.log 1) + q44) + q65) _ (HeckeWeil.Money.payRight _ _ _ q80 _ q90)
                                                                           have q92 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
                                                                           have q93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q92
                                                                           let q94 := q53 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                           have q95 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q93)
                                                                           have q96 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q66 _ q95)
                                                                           have q97 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q66 _ _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q86)) q96
                                                                           have q99 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
                                                                           have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ q99
                                                                           have q101 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q100)
                                                                           let q102 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45
                                                                           let q103 := q102 + q65
                                                                           let q104 := q80 + (q94 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                           have q105 := HeckeWeil.Money.payScale 20480000 1 (q103 + (q80 + (q94 + (HeckeWeil.Money.scale 0 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) (q103 + q104) (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q103 _ q101)
                                                                           have q106 := HeckeWeil.Money.payLeaf 471563480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                           have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q106
                                                                           have q108 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q107)
                                                                           have q109 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q105 (HeckeWeil.Money.payLeft _ _ _ q104 _ q108)
                                                                           have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q92
                                                                           have q111 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q110)
                                                                           have q113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 20480000 q16)
                                                                           have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0))) _ q113
                                                                           have q115 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q114)
                                                                           let q116 := HeckeWeil.Money.scale 0 q16
                                                                           have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0))) _ (HeckeWeil.Money.payRight _ _ _ q116 _ q89)
                                                                           have q118 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q80 _ q117)
                                                                           let q119 := q116 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
                                                                           let q120 := q119 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0)))
                                                                           have q121 := HeckeWeil.Money.payLeft _ _ _ q120 _ (@HeckeWeil.Money.payRight 20480000 q77 _ q79 q11 (@HeckeWeil.Money.payRight 20480000 q50 _ _ q11
                                                                             (@HeckeWeil.Money.payLeaf 20480000 20480000 q11)))
                                                                           have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q118 (HeckeWeil.Money.payRight _ _ _ q103 _ q121)
                                                                           have q125 := HeckeWeil.Money.payRight _ _ _ q79 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q50 q12 (@HeckeWeil.Money.payLeaf 0 20480000 q12))
                                                                           have q126 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q125)
                                                                           have q127 := HeckeWeil.Money.payRight _ _ _ q102 _ (@HeckeWeil.Money.payRight 20480000 q42 _ q64 q13 (@HeckeWeil.Money.payRight 20480000 q41 _ q40 q13
                                                                             (@HeckeWeil.Money.payLeaf 20480000 20480000 q13)))
                                                                           let q128 := q79 + q51 + q120
                                                                           have q129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q126 (HeckeWeil.Money.payLeft _ _ _ q128 _ q127)
                                                                           let q131 := q40 + HeckeWeil.Money.scale 40960000 q13
                                                                           have q132 := HeckeWeil.Money.payLeft _ _ _ q131 _ (@HeckeWeil.Money.payLeft 20480000 _ q57 q63 q35 (HeckeWeil.Money.payLeaf 20480000 20480000 q35))
                                                                           have q133 := HeckeWeil.Money.payLeft _ _ _ q128 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q132)
                                                                           let q134 := HeckeWeil.Money.scale 20480000 q35
                                                                           let q135 := q134 + q63
                                                                           let q136 := q135 + q131
                                                                           let q137 := q102 + q136
                                                                           let q138 := q137 + q128
                                                                           have q139 := HeckeWeil.Money.payScale 4096000 5 q138 (q102 + (q64 + q131) + q128) q35 q133
                                                                           have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q43)
                                                                           have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ q140
                                                                           have q142 := HeckeWeil.Money.payLeft _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q141)
                                                                           have q143 := HeckeWeil.Money.payScale 4096000 1 q138 (HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471563480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 8192000 q43) + q136 + q128) q43 q142
                                                                           have q145 := HeckeWeil.Money.payRight _ _ _ q137 _ (@HeckeWeil.Money.payLeft 40960000 _ q52 q120 q31 (@HeckeWeil.Money.payLeft 40960000 q79 _ q51 q31
                                                                             (@HeckeWeil.Money.payLeft 40960000 q72 q48 q49 q31 (HeckeWeil.Money.payLeaf 0 40960000 q31))))
                                                                           let q146 := q52 + q120
                                                                           have q147 := HeckeWeil.Money.payScale 4096000 10 q138 (q137 + q146) q31 q145
                                                                           have q149 := HeckeWeil.Money.payLeft _ _ _ q146 _ (@HeckeWeil.Money.payRight 20480000 _ _ q102 q34 (@HeckeWeil.Money.payLeft 20480000 _ q135 q42 q34
                                                                             (@HeckeWeil.Money.payRight 20480000 q37 q63 q134 q34 (HeckeWeil.Money.payLeaf 20480000 20480000 q34))))
                                                                           have q150 := HeckeWeil.Money.payRight _ _ _ q135 _ (@HeckeWeil.Money.payRight 20480000 q41 _ q40 q13 (@HeckeWeil.Money.payLeaf 20480000 20480000 q13))
                                                                           have q151 := HeckeWeil.Money.payRight 20480000 (q135 + q42) q136 q102 q13 q150
                                                                           have q152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q149 (HeckeWeil.Money.payLeft _ _ _ q146 _ q151)
                                                                           have q153 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q39)
                                                                           let q154 := q134 + q37
                                                                           have q155 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q153)
                                                                           have q162 := fun (q156 : 0 < q6) (q157 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q158 : 0 ≤ q5) => have q161 := (fun (q159 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                             (HeckeWeil.Money.DB.rpZeroPos _ _ q157 q158 q159) q156 :); (HeckeWeil.Money.refuteLe _ _ q161 :)
                                                                           have q168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                             (HeckeWeil.Money.payLeaf 0 326854842676 1)
                                                                           let q169 := q154 + (HeckeWeil.Money.scale 40960000 q39 + q41)
                                                                           have q170 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q168)
                                                                           let q171 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 471563480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45 + q169 + q146
                                                                           have q172 := HeckeWeil.Money.payScale 47158396 6931 q171 (q102 + q169 + q146) 1 (HeckeWeil.Money.payLeft _ _ _ q146 _ q170)
                                                                           have q173 := HeckeWeil.Money.payLeaf 471563480000 471583960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                           have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q173
                                                                           have q175 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q174)
                                                                           let q176 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 943147440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45 + q169 + q146
                                                                           have q177 := HeckeWeil.Money.payScale 47158396 10000 q171 q176 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q146 _ q175)
                                                                           have q178 := HeckeWeil.Money.payLeaf 471631510000 471515930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                           have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q178
                                                                           have q180 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q179)
                                                                           let q181 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45 + q169 + q146
                                                                           have q182 := HeckeWeil.Money.payScale 47151593 10000 q181 q176 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q146 _ q180)
                                                                           have q183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                             (HeckeWeil.Money.payLeaf 0 326854842676 1)
                                                                           have q184 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q183)
                                                                           let q185 := HeckeWeil.Money.scale 326854842676 1 + HeckeWeil.Money.scale 471631510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45 + q169 + q146
                                                                           have q186 := HeckeWeil.Money.payScale 47151593 6932 q181 q185 1 (HeckeWeil.Money.payLeft _ _ _ q146 _ q184)
                                                                           have q188 := HeckeWeil.Money.payLeaf 471583960000 47550000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                           have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 326854842676 1) _ q188
                                                                           have q190 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q189)
                                                                           let q191 := q46 + q169
                                                                           let q192 := q191 + q146
                                                                           have q193 := HeckeWeil.Money.payScale 5000 9510 q192 q185 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q146 _ q190)
                                                                           have q194 := HeckeWeil.Money.payRight _ _ _ q191 _ (@HeckeWeil.Money.payRight 20480000 q120 _ q52 _ (@HeckeWeil.Money.payRight 20480000 _ _ q119 _
                                                                             (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q99)))
                                                                           let q195 := q52 + (q119 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 4 0))))
                                                                           have q196 := HeckeWeil.Money.payScale 5000 4096 q192 (q191 + q195) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q194
                                                                           have q197 := HeckeWeil.Money.payRight _ _ _ (q46 + (q154 + q42)) _ (@HeckeWeil.Money.payRight 20480000 _ q54 q52 q16 (@HeckeWeil.Money.payLeft 20480000 q119 _ _ q16
                                                                             (@HeckeWeil.Money.payLeft 20480000 q116 q53 _ q16 (HeckeWeil.Money.payLeaf 0 20480000 q16))))
                                                                           have q204 := fun (q3 : 0 < q6) (q7 : q11 = q12 + q13) (q14 : q16 = Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + q11) (q17 : HeckeWeil.Money.scale 9510 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q18 : Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                             (q19 : Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (q20 : HeckeWeil.Money.scale 10000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q21 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) (q22 : Real.log 1 = 0) (q23 : 0 < q2) (q24 : q27 < q15) (q28 : q12 = HeckeWeil.Money.scale 2 q29) (q30 : q29 = -q31)
                                                                             (q32 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q33 : q34 = -q35) => have q60 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q56 (HeckeWeil.Money.payLeft _ _ _ q55 _ q59)
                                                                             (@HeckeWeil.Money.flipEq q34 _ q33) :); have q71 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q66 _ q62) q70
                                                                             (@HeckeWeil.Money.weakenEq q29 _ q30) :); have q83 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q82 (@HeckeWeil.Money.weakenEq q12 _ q28) :);
                                                                             have q84 := (HeckeWeil.Money.stepLL _ _ _ q60 (HeckeWeil.Money.stepLL _ _ _ q71 q83) :); have q88 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q87
                                                                             (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ q22) :); have q98 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q97
                                                                             (@HeckeWeil.Money.weakenEq _ _ q19) :); have q112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 (HeckeWeil.Money.payRight _ _ _ q103 _ q111)
                                                                             (@HeckeWeil.Money.flipEq _ _ q18) :); have q123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q122 (@HeckeWeil.Money.weakenEq q16 _ q14) :);
                                                                             have q124 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q88 q98) (HeckeWeil.Money.stepLL _ _ _ q112 q123) :);
                                                                             have q130 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q103 _ q121) q129 (@HeckeWeil.Money.weakenEq q11 _ q7) :);
                                                                             have q187 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q172 q177 q21) (HeckeWeil.Money.payLt _ _ _ _ _ _ q182 q186 q20) :);
                                                                             have q203 := (fun (q36 : 0 ≤ q5) => have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q143 (@HeckeWeil.Money.weakenEq _ _
                                                                             (@HeckeWeil.Money.DB.rpQ q5 0 4 q36)) :); have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q147 (@HeckeWeil.Money.flipEq _ _
                                                                             (@HeckeWeil.Money.DB.rpQ q5 0 9 q36)) :); have q163 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 4)
                                                                             (HeckeWeil.Money.protectCut _ q162 q3 q32 q36) :); have q164 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q25) q163 :);
                                                                             have q165 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q164 q23) :); have q166 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q152
                                                                             (HeckeWeil.Money.payLeft _ _ _ q146 _ q155) (HeckeWeil.Money.flipEq _ _ q165) :); have q167 := (HeckeWeil.Money.stepLL _ _ _
                                                                             (HeckeWeil.Money.stepLL _ _ _ q130 q144) (HeckeWeil.Money.stepLL _ _ _ q148 q166) :); have q198 := (HeckeWeil.Money.DB.logPosLt _ _
                                                                             (HeckeWeil.Money.DB.mulPP _ _ q164 q23) q24 :); have q199 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q191 q195 q39
                                                                             (@HeckeWeil.Money.payRight 20480000 _ q169 q46 q39 (HeckeWeil.Money.payRight _ _ _ q154 _ q153))) q197 q198 :); have q200 := (HeckeWeil.Money.stepLT _ _ _
                                                                             (HeckeWeil.Money.payLe _ _ _ _ _ _ q193 q196 q17) q199 :); have q201 := (HeckeWeil.Money.stepLT _ _ _ q167 (HeckeWeil.Money.stepTT _ _ _ q187 q200) :);
                                                                             have q202 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q84 q124) q201 :); (HeckeWeil.Money.crash _ q202 :) :);
                                                                             (HeckeWeil.Money.refuteLe _ _ q203 :)
                                                                           have q209 := fun (q205 : 0 < q8) => have q208 := (fun (q206 : q6 ≤ 0) => have q207 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q6) q206 :);
                                                                             (HeckeWeil.Money.absurdLe _ _ q207 q205 :) :); (HeckeWeil.Money.refuteLe _ _ q208 :)
                                                                           have q215 := fun (q210 : 0 < q9) (q211 : 0 ≤ q8) => have q214 := (fun (q212 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                             (HeckeWeil.Money.DB.powZero _ 1 q211 q212) q210 :); (HeckeWeil.Money.refuteLe _ _ q214 :)
                                                                           have q221 := fun (q216 : 0 < q10) (q217 : 0 ≤ q2) => have q220 := (fun (q218 : q9 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                             (HeckeWeil.Money.DB.mulBN _ _ q218 q217) q216 :); (HeckeWeil.Money.refuteLe _ _ q220 :)
                                                                           have q226 := fun (q222 : 0 < q15) => have q225 := (fun (q223 : q10 ≤ 0) => have q224 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 9 q10) q223 :);
                                                                             (HeckeWeil.Money.absurdLe _ _ q224 q222 :) :); (HeckeWeil.Money.refuteLe _ _ q225 :)
                                                                           let q228 : ℝ := Nat.cast u.base.t
                                                                           let q229 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q228
                                                                           let q231 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q228)
                                                                           let q234 := HeckeWeil.Money.scale 1 q5
                                                                           let q235 := HeckeWeil.Money.scale 100 q4
                                                                           let q237 := HeckeWeil.Money.scale 100 q231
                                                                           let q238 := HeckeWeil.Money.scale 100 q229 + q237
                                                                           let q239 := HeckeWeil.Money.scale 0 q4 + q234 + q238
                                                                           let q240 := q235 + q234
                                                                           have q241 := HeckeWeil.Money.payScale 1 100 q239 (q240 + q238) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 _ q235 q234 q4
                                                                             (@HeckeWeil.Money.payLeaf 0 100 q4)))
                                                                           let q242 := HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5
                                                                           have q243 := HeckeWeil.Money.payScale 1 1 q239 (q242 + q238) q5 (@HeckeWeil.Money.payLeft 1 _ _ q238 q5 (@HeckeWeil.Money.payRight 1 q234 _ _ q5
                                                                             (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                                           have q245 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeaf 0 100 q229)
                                                                           let q246 := HeckeWeil.Money.scale 0 q229
                                                                           have q247 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeaf 100 100 q231)
                                                                           have q250 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                                           let q251 := q246 + q237
                                                                           have q256 := fun (q227 : 0 < q229) (q230 : q231 ≤ q4) (q232 : q231 = q229) (q233 : q234 = q235) => have q244 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q243
                                                                             (HeckeWeil.Money.flipEq _ _ q233) :); have q248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q242 _ q245)
                                                                             (HeckeWeil.Money.payRight _ _ _ q242 _ q247) (HeckeWeil.Money.flipEq _ _ q232) :); have q249 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                             (HeckeWeil.Money.payRight _ _ _ q242 _ q247) (@HeckeWeil.Money.payLeft 100 q242 _ _ q4 (@HeckeWeil.Money.payLeft 100 _ q235 _ q4
                                                                             (@HeckeWeil.Money.payLeaf 0 100 q4))) q230 :); have q255 := (fun (q236 : q5 < 0) => have q252 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                             (HeckeWeil.Money.payLeft _ _ _ q251 _ q250) (HeckeWeil.Money.payZero 1 (q240 + q251)) q236 :); have q253 := (HeckeWeil.Money.stepTT _ _ _ q252
                                                                             (@HeckeWeil.Money.payLt 99 _ _ _ _ q229 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 q251 q238 q240 q229 q245) q227) :);
                                                                             have q254 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q244 q248) (HeckeWeil.Money.stepLT _ _ _ q249 q253) :);
                                                                             (HeckeWeil.Money.crash _ q254 :) :); (HeckeWeil.Money.refuteLt _ _ q255 :)
                                                                           have q265 := fun (q257 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                             (q258 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
                                                                             have q260 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q257 :); have q261 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                                             (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
                                                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q258 :); have q264 := (fun (q259 : Real.log
                                                                             (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q262 := (HeckeWeil.Money.stepTL _ _ _ q261 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                                             (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q259) :); (HeckeWeil.Money.crash _
                                                                             (HeckeWeil.Money.stepTT _ _ _ q260 q262) :) :); (HeckeWeil.Money.refuteLe _ _ q264 :)
                                                                           have q266 := HeckeWeil.Money.protectCut _ q265 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                           have q267 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                           have q268 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                             (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                           have q269 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q268
                                                                           have q270 := HeckeWeil.Money.NormLemma.tr _ _ _ q269 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                           have q271 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q270
                                                                           have q272 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q271) (HeckeWeil.Money.NormLemma.rr q228)
                                                                           have q273 := HeckeWeil.Money.Translate.yes _ _ q272 (Param.t_big u.base)
                                                                           have q274 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q273
                                                                           have q275 := HeckeWeil.Money.DB.rpPos _ q228 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                           have q276 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                           have q277 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                             (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q228 q228 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q228)))
                                                                           have q278 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q276 q277) (Param.r_eq u.base)
                                                                           have q279 := HeckeWeil.Money.DB.logPosLe _ _ q275 (HeckeWeil.Money.flipEq _ _ q278)
                                                                           have q280 := HeckeWeil.Money.NormLemma.ticomm q228 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                           have q281 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                           have q282 := HeckeWeil.Money.protectCut _ q256 (HeckeWeil.Money.DB.mulPP _ _ q266 q274) q279 (HeckeWeil.Money.DB.rpLog _ _ _ q280 q281)
                                                                             (HeckeWeil.Money.DB.mulScale 99 0 q4)
                                                                           have q283 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 4) q282
                                                                           have q284 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q25) q283
                                                                           have q285 := HeckeWeil.Money.DB.mulNN _ _ q284 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                                                                           have q286 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 1)
                                                                           have q287 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                                           have q288 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                                           have q289 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                                           have q290 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q288 q289
                                                                           have q291 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q287 q290)
                                                                           have q292 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q291) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                           have q293 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q292
                                                                           have q294 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                           have q295 := HeckeWeil.Money.NormLemma.tr _ _ _ q286 (HeckeWeil.Money.NormLemma.tr _ _ _ q293 q294)
                                                                           have q296 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q295
                                                                           have q297 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q296
                                                                           have q298 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                           have q299 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                                                           have q300 := HeckeWeil.Money.NormLemma.tr _ _ _ q299 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                           have q301 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q300
                                                                           have q302 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ q301 q294)
                                                                           have q303 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                                                                             (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q302
                                                                           have q304 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q303)
                                                                           have q305 := HeckeWeil.Money.NormLemma.tr _ _ _ q304 (HeckeWeil.Money.NormLemma.ti1' q8)
                                                                           have q306 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
                                                                           have q307 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 10)))) _ q306 q305
                                                                           have q308 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q307 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                           have q309 := HeckeWeil.Money.NormLemma.tr _ _ _ q308 (HeckeWeil.Money.NormLemma.rpnat q8 1)
                                                                           have q310 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))) (Nat.cast 2)) _
                                                                             (HeckeWeil.Money.Translate.rpowN (Arch.fogV u) 2) q309
                                                                           have q311 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q297 q298) q310
                                                                           have q312 := HeckeWeil.Money.NormLemma.tr _ _ _ q311 (@HeckeWeil.Money.NormLemma.tr _ _ q15 (@HeckeWeil.Money.NormLemma.tiass _ q2 q9)
                                                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q10 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q2 q9)))
                                                                           have q313 := HeckeWeil.Money.Translate.rdiv (Nat.cast 2) (10 ^ 1)
                                                                           have q314 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q292
                                                                           have q315 := HeckeWeil.Money.NormLemma.tr _ _ _ q314 (HeckeWeil.Money.NormLemma.qp_mul 1 0 0 9 0 4 rfl)
                                                                           have q316 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 2 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q313 q315)
                                                                           have q317 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                                                                             (@HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q316
                                                                           have q318 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q317)
                                                                           have q319 := HeckeWeil.Money.NormLemma.tr _ _ _ q318 (HeckeWeil.Money.NormLemma.ticomm q2 q26)
                                                                           have q320 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 2 true 1))
                                                                           have q321 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (OfScientific.ofScientific 2 true 1)))) _ q320 q319
                                                                           have q325 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 9) q282
                                                                           have q326 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q6) q325
                                                                           have q329 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                                                                           have q331 := fun (q1 : @Not (@LE.le ℝ _ (q2 * OfScientific.ofScientific 1 true 1 * Arch.fogV u ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ q2 (@HPow.hPow ℝ ℝ ℝ _ (L u)
                                                                             (OfScientific.ofScientific 2 true 1))))) => have q322 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q312 q321) q1 :);
                                                                             have q323 := (HeckeWeil.Money.stepLT _ _ _ q285 (HeckeWeil.Money.refuteLe _ _ q322) :); have q324 := (HeckeWeil.Money.protectCut _ q221
                                                                             (HeckeWeil.Money.protectCut _ q226 q323) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q327 := (HeckeWeil.Money.protectCut _ q209
                                                                             (HeckeWeil.Money.protectCut _ q215 q324 q326) :); have q328 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q226 q323) :);
                                                                             have q330 := (HeckeWeil.Money.protectCut _ q204 q327 q328 (HeckeWeil.Money.DB.mulLogP _ _ q323) q329 (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl)
                                                                             (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (scale_pos c.q)
                                                                             (HeckeWeil.Money.refuteLe _ _ q322) (HeckeWeil.Money.DB.powLog q8 2) (Real.log_inv q6) (HeckeWeil.Money.NormLemma.qp_pos 0 9) (Real.log_inv q25) :);
                                                                             (HeckeWeil.Money.badPair _ _ q330 q282 :)
                                                                           exact Classical.byContradiction q331))
    rw [← (c.S.calibrated T.tensor).act]
    exact pow_le_pow_left₀ dist_nonneg
      (p.absorb (c.tag v) (c.balanced v) (a σ)) _

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
