-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Path

/- Modified from ShaFiniteness.Activation.Endgame; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.SeedV

open OAI.NumberTheory.RankCircuits EC Pas ParamV OAI.NumberTheory.HeckeWeil.AR Jets

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M} {y : F t.Cut}

variable (p : SeedV t m J W l y)

include p

omit [t.Valid] in
lemma warp_pool {P : D.script.R} (h : Plain D.n W.pool P) : warp (t.act P) y = y :=
  warp_eq fun r => ((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort

lemma endpoint (hm : t.Calibrated m) {swt : SwitchV D.arena M}
    {σ w} {X : D.script.R} (h : EndpointV W J l swt σ w X)
    {G} (hG : G = permV D l σ * l.shift (fun m => -(∑ i, swt.β i m • w i))) :
    dist (unwarp (t.act X) (clip y (-C0) C0)) (warp (t.act (Op.gate G)) (clip y (-C0) C0))
      ≤ fogV u + 1 / u.P ^ (8*A) := by
  let T := W.testF J l (swt.β none) (w none)
  let g := l.shift (fun m => swt.β none m • w none)
  have tg := t.turn_gate g⁻¹
  have tt : t.Turn T := t.turn_eligible (W.testF_eligible ..)
  obtain ⟨P,Q,a,b,e⟩ := h.approx
  have gi : l.shift (fun m => -(swt.β none m • w none)) = g⁻¹ :=
    l.shift_neg (fun m => swt.β none m • w none)
  rw [gi, mul_assoc X, ← Op.gate_mul, ← hG] at e
  have tp := t.turn_plain a
  have tq := t.turn_plain b
  have tx := t.turn_eligible h.eligible
  have tk := tp.mul (tg.mul tt)
  rw [← dist_warp (t.act X), warp_unwarp, ← tx.warp_mul (t.turn_gate G)]
  have c : InCap (-C0 + -r0) C0 (clip y (-C0) C0) :=
    (inCap_clip y (by (set_option backward.isDefEq.respectTransparency false in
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
                       exact Classical.byContradiction q16) : -C0 ≤ C0)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 6500000000000000000000 1 + HeckeWeil.Money.scale 0
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.scale 6500000000000000000000 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                                                   have q3 := HeckeWeil.Money.payScale 1 100000000000000000000 (HeckeWeil.Money.scale 6500000000000000000000 1 + HeckeWeil.Money.scale 0
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.scale 6600000000000000000000 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)))) 1
                                                                                     (@HeckeWeil.Money.payLeft 100000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeft 100000000000000000000 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 6500000000000000000000 100000000000000000000 _)))
                                                                                   have q4 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 99999999999999999999 0)
                                                                                   have q5 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6600000000000000000000 1) _ q5
                                                                                   have q7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))) _ q6
                                                                                   have q8 := HeckeWeil.Money.NormLemma.rr (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q9 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q7) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 1 1 _))) (HeckeWeil.Money.flipEq _ _ q8)
                                                                                   have q10 := HeckeWeil.Money.payScale 1 6500000000000000000000 (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.scale 6600000000000000000000 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)))) 1
                                                                                     (@HeckeWeil.Money.payLeft 6500000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeft 6500000000000000000000 _ _ _ _
                                                                                     (@HeckeWeil.Money.payLeaf 100000000000000000000 6500000000000000000000 _)))
                                                                                   have q11 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)
                                                                                   have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)) _ q11
                                                                                   have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q12
                                                                                   have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q13
                                                                                   have q15 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) q14
                                                                                   have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 6499999999999999999999 0)
                                                                                   have q17 := HeckeWeil.Money.stepLL _ _ _ q9 (HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q15 q16)
                                                                                   have q18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q2 q3 q4) q17
                                                                                   have q19 := HeckeWeil.Money.payLeaf 0 1 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)
                                                                                   have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)) _ q19
                                                                                   have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q20
                                                                                   have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q21
                                                                                   have q23 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)) _ q11
                                                                                   have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q23
                                                                                   have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q24
                                                                                   have q26 := HeckeWeil.Money.NormLemma.rr (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)
                                                                                   have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ q22 (HeckeWeil.Money.payNeg _ _ _ _ q25) (HeckeWeil.Money.weakenEq _ _ q26)
                                                                                   have q28 := HeckeWeil.Money.payZero 6400000000000000000000 (HeckeWeil.Money.scale 100000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 2
                                                                                     (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 0 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))))
                                                                                   have q29 := HeckeWeil.Money.payLeaf 100000000000000000000 6400000000000000000000 1
                                                                                   have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q29
                                                                                   have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0) + (HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 0 (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0))) _ q30
                                                                                   have q32 := HeckeWeil.Money.payLt _ _ _ _ _ _ q28 q31 HeckeWeil.Money.DB.onePos
                                                                                   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                   have q34 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                                                   have q35 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                                                   have q36 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                                                   have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q34 (HeckeWeil.Money.NormLemma.tr _ _ _ q35 q36)
                                                                                   have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q37
                                                                                   have q39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q38
                                                                                   have q40 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q39 q40)
                                                                                   have q42 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                                     (@HeckeWeil.Money.NormLemma.qp_nat 63) q41) (@HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl))
                                                                                   have q43 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q41) q42
                                                                                   have q44 := HeckeWeil.Money.NormLemma.qp_add 99999999999999999999 0 6399999999999999999999 0 6499999999999999999999 0 rfl
                                                                                   have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ q43 (HeckeWeil.Money.NormLemma.plboth _ _ _ q44)
                                                                                   have q46 := HeckeWeil.Money.Translate.r_le (-C0 + -r0) (-C0) _ _ q45 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q41)
                                                                                   have q48 := HeckeWeil.Money.payLeaf 1 1 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                                                   have q49 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0) + HeckeWeil.Money.scale 0
                                                                                     (-HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)) _ q48
                                                                                   have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6500000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q49
                                                                                   have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6499999999999999999999 0)) _ q19
                                                                                   have q52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (-HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q51
                                                                                   have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6500000000000000000000 1 + HeckeWeil.Money.scale 1
                                                                                     (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)) _ q52
                                                                                   have q56 := fun (q1 : ¬-C0 + -r0 ≤ -C0) => have q47 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q46 q1) :);
                                                                                     have q54 := (HeckeWeil.Money.stepTT _ _ _ q32 (HeckeWeil.Money.payLt _ _ _ _ _ _ q50 q53 q47) :); have q55 := (HeckeWeil.Money.stepLT _ _ _ q18
                                                                                     (HeckeWeil.Money.stepLT _ _ _ q27 q54) :); (HeckeWeil.Money.crash _ q55 :)
                                                                                   exact Classical.byContradiction q56)) le_rfl
  refine (dist_triangle ..).trans (add_le_add ?_ ((dist_comm ..).trans_le
    ((tx.mul (t.turn_gate G)).nearV (tk.mul tq) e c)))
  rw [warp_clip, dist_comm]
  refine (dist_clip_le ..).trans ?_
  rw [tk.warp_mul tq, p.warp_pool b, tp.warp_mul (tg.mul tt)]
  have le : dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y) ≤ fogV u := by
    rw [← hm.act]
    exact p.testF _ (swt.β_bound none) _
  rw [← dist_warp (t.act (Op.gate g⁻¹)), ← tg.warp_mul (t.turn_gate g),
    ← tg.warp_mul tt, ← Op.gate_mul, inv_mul_cancel, Op.gate_one, t.act_one, warp_one,
    ← dist_warp (t.act P), p.warp_pool a] at le
  exact le

/-- Dummy endpoint: after conjugating by the dummy gate, the shift
acts off the bits used by the recipe for y. -/
lemma endpoint_dummy (hm : t.Calibrated m) (f) :
    unwarp (t.act (Op.gate l.dummyGate)) (clip y (-C0) C0) =
    warp (t.act (Op.gate (l.shift f * l.dummyGate))) (clip y (-C0) C0) := by
  apply (isometry_warp (t.act (Op.gate l.dummyGate))).injective
  have e : l.dummyGate * (l.shift f * l.dummyGate) = l.spare.shift f := by
    rw [l.shift_dummyGate]
    nth_rw 1 [← l.inv_dummyGate]
    exact inv_mul_cancel_left ..
  rw [warp_unwarp, ← (t.turn_gate _).warp_mul (t.turn_gate _),
    ← Op.gate_mul, e, warp_clip]
  have h : warp (t.act (Op.gate (l.spare.shift f))) y = y :=
    warp_eq fun r => (p.recipe_Y r).stable_gate hm (l.spare.shift_on f)
      (Finset.disjoint_coe.mpr l.spare_disjoint_y.symm)
  rw [h]

end OAI.NumberTheory.ShaFiniteness.Arch.SeedV
