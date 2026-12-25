-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageTor

/- Modified from ShaFiniteness.Arch.Focus; see also credits in ShaFiniteness. -/

/-!
# Shift absorption by zoom

Compare coarse readings with the finer grid `seedGridV`.
The variance difference pays for changing resolutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

namespace Canvas

def focusV (m : Meter (F t.Cut)) (x : D.View → TapeBits → u.Grid u.D) :=
  c.prism.blocks.mix fun v => m.f u.base (binV (seedGrid_dvdV u) (D.lens v) (x v))

include hm

lemma dist_focusV {x : D.View → TapeBits → u.Grid u.D}
    (hx : ∀ v, OrbitV (seedGrid_dvdV u) (x v)) :
    dist (c.prism.blocks.mix (fun v => pixelV m (x v) v)) (c.focusV m x) ≤ seedErrV u := by
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Real.log (Nat.cast (Param.r u.base))
                              let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                              let q4 := HeckeWeil.Money.scale 1 q3
                              let q5 : ℝ := Nat.cast u.base.t
                              let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
                              let q7 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                              let q8 := HeckeWeil.Money.scale 100 q6 + q7
                              let q9 := HeckeWeil.Money.scale 0 q2 + q4 + q8
                              let q10 := HeckeWeil.Money.scale 100 q2 + q4
                              have q11 := HeckeWeil.Money.payScale 1 100 q9 (q10 + q8) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                              let q12 := HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3
                              have q13 := HeckeWeil.Money.payScale 1 1 q9 (q12 + q8) q3 (@HeckeWeil.Money.payLeft 1 _ _ q8 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3 (@HeckeWeil.Money.payLeaf 1 1 q3)))
                              have q14 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                              have q15 := HeckeWeil.Money.NormLemma.ticomm q5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q16 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q17 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q15 q16)
                              let q18 := HeckeWeil.Money.scale 0 q6
                              have q19 := HeckeWeil.Money.payLeft 100 q18 (HeckeWeil.Money.scale 100 q6) q7 q6 (HeckeWeil.Money.payLeaf 0 100 q6)
                              have q20 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                              have q21 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q20)
                              have q22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q12 _ q19) q21 q17
                              have q23 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q11 q13 q14) q22
                              have q24 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                              have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                                (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                              have q27 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q25 q26) (Param.r_eq u.base)
                              have q28 := HeckeWeil.Money.DB.logPosLe _ _ q24 (HeckeWeil.Money.flipEq _ _ q27)
                              have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ q21 (@HeckeWeil.Money.payLeft 100 q12 _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q28
                              let q31 := q3 ^ HeckeWeil.Money.NormLemma.qp 0 2
                              have q35 := fun (q30 : q31 < 0) => have q34 := (fun (q32 : 0 ≤ q3) => have q33 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 2) q32 :); (HeckeWeil.Money.absurdLe _ _ q33 q30 :) :);
                                (HeckeWeil.Money.refuteLe _ _ q34 :)
                              have q40 := fun (q36 : q31⁻¹ < 0) => have q39 := (fun (q37 : 0 ≤ q31) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q31 _ (@HeckeWeil.Money.DB.invSame q31) q37) q36 :);
                                (HeckeWeil.Money.refuteLe _ _ q39 :)
                              have q41 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                              have q42 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                              have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ q42 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                              have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q43
                              have q45 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                              have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q44 q45)
                              have q47 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q2 _)) q46
                              have q48 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q47)
                              have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q50 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q2 * 100) (1 / 3)))) _ q41 q49
                              have q51 := HeckeWeil.Money.Translate.r_le _ (seedErrV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q50
                              have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                              let q55 := q18 + q7
                              let q56 := q10 + q55
                              have q66 := fun (q58 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q59 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q58 :);
                                have q62 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q59 :); have q65 := (fun (q60 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q63 := (HeckeWeil.Money.stepTL _ _ _ q62 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q61 q63) :) :); (HeckeWeil.Money.refuteLe _ _ q65 :)
                              have q67 := HeckeWeil.Money.protectCut _ q66 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q69
                              have q71 := HeckeWeil.Money.NormLemma.tr _ _ _ q70 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q71
                              have q73 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q72) (HeckeWeil.Money.NormLemma.rr q5)
                              have q74 := HeckeWeil.Money.Translate.yes _ _ q73 (Param.t_big u.base)
                              have q75 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q74
                              have q76 := HeckeWeil.Money.payLt 99 q56 q56 (q10 + q8) 0 q6 (HeckeWeil.Money.payZero 100 q56) (HeckeWeil.Money.payRight _ _ _ q10 _ q19) (HeckeWeil.Money.DB.mulPP _ _ q67 q75)
                              have q79 := fun (q1 : ¬0 ≤ seedErrV u) => have q52 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q51 q1) :); have q53 := (HeckeWeil.Money.protectCut _ q35
                                (HeckeWeil.Money.protectCut _ q40 q52) :); have q57 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q54) (HeckeWeil.Money.payZero 1 q56) q53 :);
                                have q77 := (HeckeWeil.Money.stepLT _ _ _ q29 (HeckeWeil.Money.stepTT _ _ _ q57 q76) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q77) :)
                              exact Classical.byContradiction q79))
  rw [dist_comm,focusV]
  simp only [pixelV]
  rw [(c.prism_splitsV hm).dist_mix_f_sq u.base (fun v => (hx v).bin_balanced _)
    (fun v => ((hx v).mono (dvd_seedGridV u)).bin_balanced _)
    (fun v => bin_finerV (dvd_seedGridV u) _ _ (x v)),
    t.rate_cut,one_mul,grid_logV,grid_logV,← mul_sub]
  exact variance_gapV u

lemma dist_image_focusV {x : TapeBits → u.Grid u.D} (hx : OrbitV (seedGrid_dvdV u) x) :
    dist (c.imageV m x) (c.focusV m (fun _ => x)) ≤ seedErrV u :=
  c.dist_focusV hm (fun _ => hx)

variable {M : Type} (l : LayoutV u M) {α : Type}

def twitchV (D : ActDataV u) (l : LayoutV u M) (f : M → u.Γ) (v : D.View) :=
  shiftCenterV D.arena l (roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ f)

set_option maxHeartbeats 4000000 in
lemma dist_twitchV (f : M → u.Γ) :
    dist (m.act (l.shift f) (c.photoV m l)) (c.focusV m (twitchV D l f)) ≤
      seedErrV u + seedErrV u := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := @act_imageV qi1 _ _ _ _ qi2 _ hm (cellsV u) (widthV u s) c _ (@orbit_centerV u D M l) (LayoutV.shift l f)
   have q2 := @Tape.fullR (ActDataV.script D) S t
   have q3 := @instFThOfFlagTheory (Tape.Cut t) qi1
   have q4 := @ActDataV.nf u D
   have q5 := @ActDataV.gal u D
   let q6 := D.arena
   let q7 := imageV c m (shiftCenterV q6 l f)
   have q8 := @congrArg _ Prop (Meter.act m (LayoutV.shift l f) (photoV c m l)) q7 (fun _a => dist _a (focusV c m (twitchV D l f)) ≤ seedErrV u + seedErrV u) q1
   have q9 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q10 := @NumberField.Embeddings.instNonemptyRingHom _ _ _ _ Complex.instCharZero q4 Complex.isAlgClosed
   have q11 := @NumberField.instNonemptyInfinitePlaceOfRingHomComplex _ _ q10
   have q12 := @prism_splitsV qi1 _ _ _ _ qi2 _ hm (cellsV u) (widthV u s) c
   have q14 := Dvd.dvd.trans (bins_dvdV u) (@dvd_refl ℕ Nat.instMonoid (ParamV.D u))
   have q15 := @OrbitV.mono _ _ _ _ (@dvd_refl ℕ Nat.instMonoid (ParamV.D u)) _ (@shiftCenter_orbitV u _ q4 q5 q6 M l f) (bins_dvdV u)
   have q17 := fun (q13 : NumberField.InfinitePlace (ActDataV.script D).K) => @OrbitV.bin_balanced _ _ _ (instNeZeroNatR u) (instNeZeroNatD u) q14 _ q15 (ActDataV.lens D q13)
   have q19 := instNeZeroNatSeedGridV u
   have q20 := seedGrid_dvdV u
   have q24 := fun (q18 : NumberField.InfinitePlace (ActDataV.script D).K) => have q21 := (@shiftCenter_orbitV u _ q4 q5 q6 M l (roundedV q6 q20 (ActDataV.lens D q18) ∘ f) :); have q22 := (@OrbitV.mono _ _ _ _ (@dvd_refl ℕ Nat.instMonoid
     (ParamV.D u)) (twitchV D l f q18) q21 (bins_dvdV u) :); (@OrbitV.bin_balanced _ _ _ (instNeZeroNatR u) (instNeZeroNatD u) q14 _ q22 (ActDataV.lens D q18) :)
   have q28 := fun (q25 : NumberField.InfinitePlace (ActDataV.script D).K) => have q26 := (@rounded_distV _ q19 _ _ q4 q5 q6 M l q20 (ActDataV.lens D q25) f :);
     (@OrbitV.prob_ne_bin _ _ _ _ (instNeZeroNatD u) (instNeZeroNatR u) (instNeZeroNatD u) (@dvd_refl ℕ Nat.instMonoid (ParamV.D u)) _ (twitchV D l f q25) (@shiftCenter_orbitV u _ q4 q5 q6 M l f) (bins_dvdV u) _ _ q26 :)
   have q29 := @dist_mixV qi1 _ _ _ _ qi2 _ hm _ _ _ _ q11 q12 _ q17 q24 _ q28
   have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 16)
   let q32 : ℝ := Nat.cast u.dim
   let q33 : ℝ := Nat.cast (R u)
   let q34 : ℝ := Nat.cast (seedGridV u)
   have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q36 : ℝ := Nat.cast (ParamV.D u)
   let q37 := grainV u (18 * q32 * q33 * (1 / q34 + 3 / q36))
   let q38 : ℝ := Nat.cast (Param.r u.base)
   let q39 := Real.log q38
   let q40 := HeckeWeil.Money.NormLemma.qp 99 0 * q39
   let q41 := q40 ^ HeckeWeil.Money.NormLemma.qp 0 2
   let q42 := Real.log q41
   let q43 := Real.log q41⁻¹
   let q44 := HeckeWeil.Money.scale 24576 q43
   have q45 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payLeaf 24576 24576 q42)
   let q46 := Real.log q40
   let q47 := HeckeWeil.Money.scale 30720000 q46 + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q48 := Real.log q33
   let q49 := HeckeWeil.Money.scale 6144 q48
   let q50 := q49 + HeckeWeil.Money.scale 203928948 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q51 := Real.log q39
   let q52 := HeckeWeil.Money.scale 30724096 q51
   let q53 := q50 + (HeckeWeil.Money.scale 3069952234529117 (Real.log 1) + q52)
   have q54 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q45)
   let q55 := q34⁻¹
   let q56 := Real.log q55
   let q57 := Real.log q34
   let q58 := HeckeWeil.Money.scale 6144 q57
   let q59 := q33 * q32
   let q60 := Real.log q59
   let q61 := HeckeWeil.Money.scale 6144 q60
   let q62 := HeckeWeil.Money.scale 12288 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q61
   let q63 := HeckeWeil.Money.scale 6144 q56 + q58 + q62
   let q64 := Real.log q32
   let q65 := q36⁻¹
   let q66 := HeckeWeil.Money.NormLemma.qp 2 0 * q65
   let q67 := q55 + q66
   let q68 := q67 * q59
   let q69 := Real.log q68
   let q70 := HeckeWeil.Money.scale 6144 q69
   let q71 := HeckeWeil.Money.scale 3069952000000000 q64 + q70
   let q72 := Real.log q67
   let q73 := HeckeWeil.Money.scale 6144 q72
   let q74 := HeckeWeil.Money.NormLemma.qp 17 0 * q68
   let q75 := Real.log q74
   let q76 := HeckeWeil.Money.scale 6144 q75
   let q77 := q76 + HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
   let q78 := q73 + q77
   let q79 := q71 + q78
   let q80 := q63 + q79
   let q81 := √q74
   let q82 := Real.log q81
   let q83 := HeckeWeil.Money.scale 12288 q82
   let q84 := √q81
   let q85 := Real.log q84
   let q86 := q83 + HeckeWeil.Money.scale 24576 q85
   let q87 := √q39
   let q88 := Real.log q87
   let q89 := HeckeWeil.Money.scale 24576 q88
   let q90 := q87⁻¹
   let q91 := Real.log q90
   let q92 := q86 + (q89 + HeckeWeil.Money.scale 24576 q91)
   let q93 := q90 * q39
   let q94 := Real.log q93
   let q95 := HeckeWeil.Money.scale 24576 q94
   let q96 := q84 * q93
   let q97 := Real.log q96
   let q98 := HeckeWeil.Money.scale 24576 q97
   let q99 := q95 + q98
   let q100 := HeckeWeil.Money.NormLemma.qp 199 0 * q96
   let q101 := Real.log q100
   let q102 := HeckeWeil.Money.scale 24576 q101
   let q103 := q99 + (q102 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q104 := q92 + q103
   let q105 : ℝ := Nat.cast u.base.t
   let q106 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q105
   let q107 := Real.log q106
   let q108 := HeckeWeil.Money.scale 30699520 q107
   let q109 := Real.log q105
   let q110 := HeckeWeil.Money.scale 30699520 q109
   let q111 := q108 + q110
   let q112 := q40 ^ 5000
   let q113 := Real.log q112
   let q114 := HeckeWeil.Money.scale 6144 q113
   let q115 := q112 * q33
   let q116 := Real.log q115
   let q117 := HeckeWeil.Money.scale 6144 q116
   let q118 := q114 + q117
   let q119 := q111 + q118
   let q120 := q105 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
   let q121 := Real.log q120
   let q122 := HeckeWeil.Money.scale 3069952000000000 q121
   let q123 := q122 + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log
     (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q124 := q119 + q123
   let q125 := q104 + q124
   have q126 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q54)
   let q127 := HeckeWeil.Money.scale 49152 q42
   have q128 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeaf 24576 24576 q43)
   have q129 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q128)
   have q130 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q129)
   have q131 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q126) q130 (@HeckeWeil.Money.flipEq q43 _ (@Real.log_inv q41))
   have q132 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeaf 0 6144 q56)
   have q133 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q132)
   let q134 := HeckeWeil.Money.scale 49152 q43
   let q135 := q127 + q134
   let q136 := q53 + (q47 + q135)
   have q137 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q133)
   let q138 := HeckeWeil.Money.scale 0 q56
   have q139 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeaf 0 6144 q57)
   have q140 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q139)
   have q141 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q140)
   have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ q137 (HeckeWeil.Money.payNeg _ _ _ _ q141) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q34))
   have q143 := HeckeWeil.Money.payLeft _ _ _ q103 _ (@HeckeWeil.Money.payRight 24576 _ _ q86 q91 (@HeckeWeil.Money.payRight 24576 _ _ q89 q91 (@HeckeWeil.Money.payLeaf 0 24576 q91)))
   let q144 := q138 + HeckeWeil.Money.scale 0 q57
   let q145 := q144 + q62
   let q146 := q145 + q79
   let q147 := q136 + q146
   have q148 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q143)
   let q149 := HeckeWeil.Money.scale 0 q91
   have q150 := HeckeWeil.Money.payLeft _ _ _ q149 _ (HeckeWeil.Money.payLeaf 0 24576 q88)
   have q151 := HeckeWeil.Money.payLeft _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q86 _ q150)
   have q152 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q151)
   have q153 := HeckeWeil.Money.payLe _ _ _ _ _ _ q148 (HeckeWeil.Money.payNeg _ _ _ _ q152) (@HeckeWeil.Money.weakenEq q91 _ (@Real.log_inv q87))
   have q154 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payLeft 30720000 _ q47 q135 q46 (@HeckeWeil.Money.payLeft 30720000 _ _ _ q46 (@HeckeWeil.Money.payLeaf 0 30720000 q46)))
   let q155 := HeckeWeil.Money.scale 0 q88 + q149
   let q156 := q86 + q155
   let q157 := q156 + q103
   let q158 := q157 + q124
   have q159 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q154)
   let q160 := HeckeWeil.Money.scale 0 q46
   let q161 := q160 + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q135
   let q162 := q53 + q161 + q146
   have q163 := HeckeWeil.Money.payScale 6144 5000 (q162 + q158) (q147 + q158) q46 q159
   have q164 := HeckeWeil.Money.payLeft _ _ _ q123 _ (@HeckeWeil.Money.payRight 6144 q118 _ q111 q113 (@HeckeWeil.Money.payLeft 6144 q114 _ q117 q113 (@HeckeWeil.Money.payLeaf 6144 6144 q113)))
   have q165 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q164)
   have q166 := HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q165 (@HeckeWeil.Money.flipEq q113 _ (@HeckeWeil.Money.DB.powLog q40 5000))
   have q167 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q131 q142) (HeckeWeil.Money.stepLL _ _ _ q153 q166)
   have q168 := HeckeWeil.Money.payLeaf 3069952234529117 3069952061374464 (Real.log 1)
   have q169 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q168)
   have q170 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q169)
   let q171 := HeckeWeil.Money.scale 12288 q113 + q117
   let q172 := q111 + q171
   let q173 := q172 + q123
   have q174 := HeckeWeil.Money.payLeft _ _ _ (q157 + q173) _ q170
   have q175 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3069952061374464 _) q174 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q176 := HeckeWeil.Money.payLeaf 0 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
   have q177 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q176
   have q178 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q177)
   have q179 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q178)
   let q180 := HeckeWeil.Money.scale 6139904295903581 (Real.log 1) + q52
   let q181 := q50 + q180 + q161 + q146
   have q182 := HeckeWeil.Money.payLeaf 30711808 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q122 _ q182)
   let q184 := q99 + (q102 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q185 := q156 + q184
   have q186 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q183)
   let q187 := q122 + HeckeWeil.Money.scale 30736384 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   let q188 := q185 + (q172 + (q187 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))))
   let q189 := q181 + q188
   have q190 := HeckeWeil.Money.payScale 24576 1 (q181 + (q185 + q173)) q189 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q181 _ q186)
   have q191 := HeckeWeil.Money.payLeaf 24576 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
   have q192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q191
   have q193 := HeckeWeil.Money.payRight _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q187 _ q192)
   have q194 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q193)
   have q195 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q181 _ q179) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q190 q194) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 199 24 1 7 rfl))
   have q196 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payLeft 73728 q50 _ q180 _ (@HeckeWeil.Money.payRight 73728 _ _ q49 _ (@HeckeWeil.Money.payLeaf 203928948 73728 _)))
   have q197 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q196)
   let q198 := q49 + HeckeWeil.Money.scale 204002676 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q199 := HeckeWeil.Money.payScale 24576 3 q189 (q198 + q180 + q161 + q146 + q188) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q197
   have q200 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payRight 24576 q180 _ q198 _ (@HeckeWeil.Money.payLeft 24576 _ _ q52 _ (@HeckeWeil.Money.payLeaf 6139904295903581 24576 _)))
   have q201 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q200)
   have q202 := HeckeWeil.Money.payLe _ _ _ _ _ _ q194 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q199 q201) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
   have q203 := HeckeWeil.Money.payRight _ _ _ q71 _ (@HeckeWeil.Money.payRight 6144 _ q77 q73 _ (@HeckeWeil.Money.payRight 6144 _ _ q76 _ (@HeckeWeil.Money.payLeaf 0 6144 _)))
   let q204 := HeckeWeil.Money.scale 6139904295928157 (Real.log 1) + q52
   let q205 := q198 + q204 + q161
   have q206 := HeckeWeil.Money.payRight _ _ _ q205 _ (HeckeWeil.Money.payRight _ _ _ q145 _ q203)
   have q207 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payLeft 6144 q198 _ q204 _ (@HeckeWeil.Money.payRight 6144 _ _ q49 _ (@HeckeWeil.Money.payLeaf 204002676 6144 _)))
   let q208 := q73 + (q76 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0)))
   let q209 := q71 + q208
   let q210 := q145 + q209
   have q211 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q210 _ q207)
   let q212 := q49 + HeckeWeil.Money.scale 204008820 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q213 := q212 + q204 + q161
   let q214 := q213 + q210
   let q215 := q214 + q188
   have q216 := HeckeWeil.Money.payScale 6144 1 (q205 + q210 + q188) q215 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q211
   have q217 := HeckeWeil.Money.payLeaf 6144 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))
   have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q217
   have q219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q218
   have q220 := HeckeWeil.Money.payRight _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q187 _ q219)
   have q221 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q220)
   have q222 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q206) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 q221) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 17 1 1 8 rfl))
   have q223 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q175 q195) (HeckeWeil.Money.stepLL _ _ _ q202 q222)
   have q224 := HeckeWeil.Money.payLeft _ _ _ q209 _ (@HeckeWeil.Money.payRight 12288 q62 _ q144 _ (@HeckeWeil.Money.payLeft 12288 _ _ q61 _ (@HeckeWeil.Money.payLeaf 12288 12288 _)))
   have q225 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payRight _ _ _ q213 _ q224)
   let q226 := q144 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q61)
   let q227 := q226 + q209
   have q228 := HeckeWeil.Money.payScale 6144 2 q215 (q213 + q227 + q188) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q225
   have q229 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payRight 6144 q204 _ q212 _ (@HeckeWeil.Money.payLeft 6144 _ _ q52 _ (@HeckeWeil.Money.payLeaf 6139904295928157 6144 _)))
   have q230 := HeckeWeil.Money.payLeft _ _ _ q188 _ (HeckeWeil.Money.payLeft _ _ _ q227 _ q229)
   have q231 := HeckeWeil.Money.payLe _ _ _ _ _ _ q221 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q228 q230) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 8 2 2 0 rfl))
   have q232 := HeckeWeil.Money.payLeaf 24576 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q122 _ q232)
   have q234 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q233)
   let q235 := q212 + (HeckeWeil.Money.scale 6139904295934301 (Real.log 1) + q52)
   let q236 := q235 + q161 + q227
   let q237 := q122 + HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   let q238 := q185 + (q172 + (q237 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have q239 := HeckeWeil.Money.payScale 30711808 1 (q236 + q238) (q236 + (q185 + (q172 + (q187 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log
     (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q236 _ q234)
   have q240 := HeckeWeil.Money.payLeaf 0 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _ q240
   have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q241
   have q243 := HeckeWeil.Money.payRight _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q187 _ q242)
   have q244 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q243)
   have q245 := HeckeWeil.Money.payLeaf 30711808 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q246 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q245)
   have q247 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payRight _ _ _ q235 _ q246)
   have q248 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 q244) (HeckeWeil.Money.payLeft _ _ _ q238 _ q247) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q249 := HeckeWeil.Money.payLeaf 142585204 61423616 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q250 := HeckeWeil.Money.scale 6139904265222493 (Real.log 1) + q52
   have q251 := HeckeWeil.Money.payLeft _ _ _ q250 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q249)
   let q252 := q160 + HeckeWeil.Money.scale 61423616 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q253 := q252 + q135
   have q254 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q251)
   let q255 := q49 + HeckeWeil.Money.scale 142585204 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q256 := q255 + q250 + q253
   let q257 := q256 + q227
   have q258 := HeckeWeil.Money.payScale 30711808 2 (q257 + q238) (q212 + q250 + q253 + q227 + q238) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q238 _ q254)
   have q259 := HeckeWeil.Money.payLeft _ _ _ q253 _ (@HeckeWeil.Money.payRight 30711808 q250 _ q212 _ (@HeckeWeil.Money.payLeft 30711808 _ _ q52 _ (@HeckeWeil.Money.payLeaf 6139904265222493 30711808 _)))
   have q260 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payLeft _ _ _ q227 _ q259)
   have q261 := HeckeWeil.Money.payRight _ _ _ q257 _ (@HeckeWeil.Money.payRight 30711808 _ _ q185 _ (@HeckeWeil.Money.payRight 30711808 _ _ q172 _ (@HeckeWeil.Money.payRight 30711808 _ _ q237 _ q242)))
   have q262 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q258 q260) q261 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q263 := HeckeWeil.Money.payLeft _ _ _ q184 _ (@HeckeWeil.Money.payLeft 24576 _ q86 q155 q85 (@HeckeWeil.Money.payRight 24576 _ _ q83 q85 (@HeckeWeil.Money.payLeaf 0 24576 q85)))
   let q264 := q172 + (q237 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q265 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q263)
   let q266 := HeckeWeil.Money.scale 0 q85
   let q267 := q83 + q266
   let q268 := q267 + q155 + q184
   have q269 := HeckeWeil.Money.payScale 12288 2 (q257 + (q268 + q264)) (q257 + (q185 + q264)) q85 q265
   have q270 := HeckeWeil.Money.payLeft _ _ _ q184 _ (@HeckeWeil.Money.payLeft 12288 q267 _ q155 q82 (@HeckeWeil.Money.payLeft 12288 q83 _ q266 q82 (@HeckeWeil.Money.payLeaf 12288 12288 q82)))
   have q271 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q264 _ q270)
   have q272 := HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q271 (@HeckeWeil.Money.weakenEq _ q82 (@HeckeWeil.Money.DB.sqrtLog q81 (@Real.sqrt_nonneg q74)))
   have q273 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q231 q248) (HeckeWeil.Money.stepLL _ _ _ q262 q272)
   have q274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 3069952000000000 q121)
   have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q274
   let q276 := HeckeWeil.Money.scale 24576 q82 + q266 + q155 + q184
   have q277 := HeckeWeil.Money.payRight _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q275)
   let q278 := HeckeWeil.Money.scale 0 q121
   let q279 := q278 + HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log
     (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q280 := q257 + (q276 + (q172 + q279))
   have q281 := HeckeWeil.Money.payScale 30699520 100000000 q280 (q257 + (q276 + q264)) q121 (HeckeWeil.Money.payRight _ _ _ q257 _ q277)
   have q282 := HeckeWeil.Money.payLeft _ _ _ q279 _ (@HeckeWeil.Money.payLeft 30699520 q111 _ q171 q109 (@HeckeWeil.Money.payRight 30699520 q110 _ q108 q109 (@HeckeWeil.Money.payLeaf 30699520 30699520 q109)))
   have q283 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q276 _ q282)
   let q284 := q108 + HeckeWeil.Money.scale 61399040 q109
   let q285 := q284 + q171
   let q286 := q285 + q279
   let q287 := q276 + q286
   have q288 := HeckeWeil.Money.payScale 30699520 1 q280 (q257 + q287) q109 q283
   have q289 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q105)
   have q290 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q289)
   let q291 := HeckeWeil.Money.scale 0 q60
   have q292 := HeckeWeil.Money.payRight 6144 q291 q61 (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) q60 (HeckeWeil.Money.payLeaf 0 6144 q60)
   have q293 := HeckeWeil.Money.payLeft _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q292)
   have q294 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q293)
   have q295 := HeckeWeil.Money.payLeft _ _ _ q253 _ (@HeckeWeil.Money.payLeft 6144 q255 _ q250 q48 (@HeckeWeil.Money.payLeft 6144 q49 _ _ q48 (@HeckeWeil.Money.payLeaf 6144 6144 q48)))
   let q296 := q144 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q291)
   have q297 := HeckeWeil.Money.payLeft _ _ _ (q296 + q209) _ q295
   have q298 := HeckeWeil.Money.payLeft _ _ _ q208 _ (@HeckeWeil.Money.payLeft 6144 _ _ q70 q64 (@HeckeWeil.Money.payLeaf 3069952000000000 6144 q64))
   let q299 := HeckeWeil.Money.scale 12288 q48 + HeckeWeil.Money.scale 142585204 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q300 := q299 + q250
   let q301 := q300 + q253
   have q302 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q296 _ q298)
   have q303 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q287 _ q297) (HeckeWeil.Money.payLeft _ _ _ q287 _ q302)
   have q304 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q33)
   have q305 := HeckeWeil.Money.Translate.yes _ _ q304 (And.right (@And.right _ _ (@R_bounds u)))
   have q306 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q305
   have q307 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q32)
   have q308 := HeckeWeil.Money.Translate.yes _ _ q307 (And.left (dim_bounds u))
   have q309 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q308
   have q310 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q306 q309)
   have q311 := HeckeWeil.Money.payLe _ _ _ _ _ _ q294 q303 (HeckeWeil.Money.weakenEq _ _ q310)
   have q312 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q281 q288 q290) q311
   have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))) _ (HeckeWeil.Money.payLeaf 6144 6144 q75)
   let q314 := HeckeWeil.Money.scale 3069952000006144 q64
   let q315 := q314 + q70
   have q316 := HeckeWeil.Money.payRight _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q313)
   have q317 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q296 _ q316)
   let q318 := q268 + q286
   have q319 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q34)
   have q320 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q34) q319
   have q321 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q36)
   have q322 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q36) q321
   have q323 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 2 0 q65) q322
   have q324 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q33)
   have q325 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q32)
   have q326 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.addNN _ _ q320 q323) (HeckeWeil.Money.DB.mulNN _ _ q324 q325)
   have q327 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 17 0 q68) q326
   have q328 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q327)
   have q329 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6144 2 _ _ q82 (@HeckeWeil.Money.payRight 12288 _ q287 _ q82 (@HeckeWeil.Money.payLeft 12288 q268 q276 q286 q82 q270)))
     (HeckeWeil.Money.payLeft _ _ _ q318 _ q317) q328
   have q330 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payLeaf 0 6144 q69)
   let q331 := HeckeWeil.Money.scale 12288 q75 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
   have q332 := HeckeWeil.Money.payLeft _ _ _ (q73 + q331) _ q330
   have q333 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q296 _ q332)
   have q334 := HeckeWeil.Money.payLeft _ _ _ q331 _ (HeckeWeil.Money.payLeaf 6144 6144 q72)
   let q335 := q314 + HeckeWeil.Money.scale 0 q69
   have q336 := HeckeWeil.Money.payRight _ _ _ q296 _ (HeckeWeil.Money.payRight _ _ _ q335 _ q334)
   have q337 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q301 _ q336)
   have q338 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q337 (@HeckeWeil.Money.payLeft 6144 _ _ q318 q60 (@HeckeWeil.Money.payRight 6144 _ _ q301 q60 (@HeckeWeil.Money.payLeft 6144 q296 q226 _ q60 (HeckeWeil.Money.payRight _ _ _ q144 _ q292))))
   have q339 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q33) (HeckeWeil.Money.NormLemma.rr q38)
   have q340 := HeckeWeil.Money.Translate.yes _ _ q339 (And.left (@And.right _ _ (@R_bounds u)))
   have q341 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q306 q340)
   have q342 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q38 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q38 q38 _ _
     (HeckeWeil.Money.NormLemma.rr q38) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q38 99))
   have q343 := HeckeWeil.Money.Translate.r_le _ _ _ _ q342 (HeckeWeil.Money.NormLemma.rr (P u))
   have q344 := HeckeWeil.Money.Translate.yes _ _ q343 (@And.left _ _ (@P_bounds u))
   have q345 := HeckeWeil.Money.DB.evenPos _ 200000000 (HeckeWeil.Money.stepTL _ _ _ q341 q344)
   have q346 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
   have q347 := HeckeWeil.Money.NormLemma.tr _ _ _ q346 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
   have q348 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q347
   have q349 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q36) q348
   have q350 := HeckeWeil.Money.Translate.yes _ _ q349 (D_real u)
   have q351 := HeckeWeil.Money.stepTL _ _ _ q345 (HeckeWeil.Money.flipEq _ _ q350)
   have q352 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q36) q351
   have q353 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 2 0 q65) q352
   have q354 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addNP _ _ q320 q353) (HeckeWeil.Money.DB.mulPP _ _ q306 q309)
   have q355 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q354)
   have q356 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q333) q338 q355
   let q357 := HeckeWeil.Money.scale 12288 q72
   have q358 := HeckeWeil.Money.payRight _ _ _ q335 _ (HeckeWeil.Money.payRight _ _ _ q357 _ q313)
   have q359 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q226 _ q358)
   have q360 := HeckeWeil.Money.payRight _ _ _ q335 _ (@HeckeWeil.Money.payRight 6144 _ q77 q357 _ (@HeckeWeil.Money.payRight 6144 _ _ q76 _ (@HeckeWeil.Money.payLeaf 0 6144 _)))
   have q361 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q226 _ q360)
   let q362 := q357 + q77
   have q363 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q330)
   have q364 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q301 _ q363)
   have q365 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q361) q364
   have q366 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q359) q365 (@HeckeWeil.Money.weakenEq q75 _ (@HeckeWeil.Money.DB.mulLogP _ q68 (@HeckeWeil.Money.DB.Same.pos q68 q74
     (HeckeWeil.Money.DB.scaleSame 17 0 q68) q354)))
   have q367 := HeckeWeil.Money.stepLL _ _ _ q329 (HeckeWeil.Money.stepLL _ _ _ q356 q366)
   have q368 := HeckeWeil.Money.stepLL _ _ _ q273 (HeckeWeil.Money.stepLL _ _ _ q312 q367)
   have q369 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q167 q223) q368
   let q370 := q315 + q362
   let q371 := q226 + q370
   have q372 := HeckeWeil.Money.payLeft _ _ _ q371 _ (@HeckeWeil.Money.payRight 24576 _ q253 q300 q42 (@HeckeWeil.Money.payRight 24576 _ q135 q252 q42 (@HeckeWeil.Money.payLeft 24576 _ q127 q134 q42
     (HeckeWeil.Money.payLeaf 24576 24576 q42))))
   let q373 := HeckeWeil.Money.scale 24576 q42
   let q374 := q373 + q134
   let q375 := q300 + (q252 + q374) + q371 + q318
   have q376 := HeckeWeil.Money.payScale 8192 3 q375 (q301 + q371 + q318) q42 (HeckeWeil.Money.payLeft _ _ _ q318 _ q372)
   have q377 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payLeft 8192 q252 _ q374 q46 (@HeckeWeil.Money.payLeft 8192 q160 _ _ q46 (@HeckeWeil.Money.payLeaf 0 8192 q46)))
   have q378 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q377)
   let q379 := HeckeWeil.Money.scale 8192 q46
   let q380 := q379 + HeckeWeil.Money.scale 61423616 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q381 := q380 + q374
   have q382 := HeckeWeil.Money.payScale 8192 1 q375 (q300 + q381 + q371 + q318) q46 q378
   let q387 := HeckeWeil.Money.scale 1 q40
   let q388 := HeckeWeil.Money.scale 100 q39
   let q390 := HeckeWeil.Money.scale 0 q39
   let q391 := HeckeWeil.Money.scale 100 q48 + HeckeWeil.Money.scale 100 (Real.log 1)
   let q392 := q390 + q387 + q391
   have q393 := HeckeWeil.Money.payScale 1 100 q392 (q388 + q387 + q391) q39 (@HeckeWeil.Money.payLeft 100 _ _ _ q39 (@HeckeWeil.Money.payLeft 100 _ q388 q387 q39 (@HeckeWeil.Money.payLeaf 0 100 q39)))
   let q394 := HeckeWeil.Money.scale 2 q40
   let q395 := q390 + q394
   let q396 := q395 + q391
   have q397 := HeckeWeil.Money.payScale 1 1 q392 q396 q40 (@HeckeWeil.Money.payLeft 1 _ _ q391 q40 (@HeckeWeil.Money.payRight 1 q387 _ q390 q40 (@HeckeWeil.Money.payLeaf 1 1 q40)))
   have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q48) _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
   have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 100 100 q48)
   have q403 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payLeaf 0 100 q39)
   have q404 := HeckeWeil.Money.payLeft 100 q395 (q388 + q394) q391 q39 q403
   have q410 := fun (q383 : q48 ≤ q39) (q384 : Real.log 1 ≤ q48) (q385 : Real.log 1 = 0) (q386 : q387 = q388) => have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q397 (HeckeWeil.Money.flipEq _ _ q386) :);
     have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 q396) (HeckeWeil.Money.payRight _ _ _ q395 _ q399) (HeckeWeil.Money.flipEq _ _ q385) :); have q401 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q395 _ q399) (@HeckeWeil.Money.payRight 100 q391 _ q395 q48 (@HeckeWeil.Money.payLeft 100 _ _ _ q48 (@HeckeWeil.Money.payLeaf 100 100 q48))) q384 :); have q405 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q395 _ q402) q404 q383 :); have q409 := (fun (q389 : q40 < 0) => have q406 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q391 q40 (@HeckeWeil.Money.payRight 1 q387 q394 q388 q40
     (@HeckeWeil.Money.payLeaf 1 1 q40))) (@HeckeWeil.Money.payZero 1 _) q389 :); have q407 := (HeckeWeil.Money.stepLT _ _ _ q401 (HeckeWeil.Money.stepLT _ _ _ q405 q406) :); have q408 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q398 q400) q407 :); (HeckeWeil.Money.crash _ q408 :) :); (HeckeWeil.Money.refuteLt _ _ q409 :)
   have q411 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q305
   have q412 := HeckeWeil.Money.protectCut _ q410 (HeckeWeil.Money.DB.logPosLe _ _ q306 q340) q411 Real.log_one (HeckeWeil.Money.DB.mulScale 99 0 q39)
   have q413 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 2 q412)
   have q414 := HeckeWeil.Money.payLeft _ _ _ q381 _ (@HeckeWeil.Money.payRight 12288 _ q250 q299 q51 (@HeckeWeil.Money.payRight 12288 _ q52 _ q51 (@HeckeWeil.Money.payLeaf 30711808 12288 q51)))
   have q415 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q414)
   let q416 := q299 + (HeckeWeil.Money.scale 6139904265222493 (Real.log 1) + HeckeWeil.Money.scale 30711808 q51) + q381 + q371
   have q417 := HeckeWeil.Money.payRight _ _ _ q416 _ (@HeckeWeil.Money.payLeft 24576 q268 _ q286 q88 (@HeckeWeil.Money.payLeft 24576 _ _ q184 q88 (@HeckeWeil.Money.payRight 24576 q155 _ q267 q88 q150)))
   let q418 := q89 + q149
   let q419 := q267 + q418
   have q420 := HeckeWeil.Money.payScale 12288 2 (q416 + q318) (q416 + (q419 + q184 + q286)) q88 q417
   have q425 := fun (q421 : 0 ≤ q40) => have q424 := (fun (q422 : q39 < 0) => have q423 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 99 0 q39) q422 :); (HeckeWeil.Money.absurdLt _ _ q423 q421 :) :);
     (HeckeWeil.Money.refuteLt _ _ q424 :)
   have q426 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.protectCut _ q425 q412)
   have q427 := HeckeWeil.Money.payLe _ _ _ _ _ _ q415 q420 (HeckeWeil.Money.flipEq _ _ q426)
   have q428 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q382 q413) q427
   have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (HeckeWeil.Money.payLeaf 0 24576 q101)
   have q430 := HeckeWeil.Money.payRight _ _ _ q419 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q429)
   have q431 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q430)
   let q432 := HeckeWeil.Money.scale 0 q101
   have q433 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q432 _ q177)
   have q434 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q433)
   have q435 := HeckeWeil.Money.payRight 24576 q98 (HeckeWeil.Money.scale 49152 q97) q95 q97 (HeckeWeil.Money.payLeaf 24576 24576 q97)
   let q436 := q432 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q437 := HeckeWeil.Money.payRight _ _ _ q419 _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q435)
   have q438 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q437)
   have q439 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q416 _ q434) q438
   have q440 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q39 q39 (@HeckeWeil.Money.NormLemma.qp_nat 1)
     (@HeckeWeil.Money.NormLemma.rr q39))) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q39) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q39 q39 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 1 0 199 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q39)))
   have q441 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 17) (HeckeWeil.Money.NormLemma.rr q32)
   have q442 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q441 (HeckeWeil.Money.NormLemma.rr q33)
   have q443 := HeckeWeil.Money.NormLemma.tr _ _ _ q442 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q32 q33) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q59 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q32 q33)))
   have q444 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 q34) (HeckeWeil.Money.NormLemma.ti1' q55)
   have q445 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.rr q65)
   have q446 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 3 q36) q445
   have q447 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q444 q446
   have q448 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q443 q447
   have q449 := HeckeWeil.Money.NormLemma.tr _ _ _ q448 (@HeckeWeil.Money.NormLemma.tr _ _ q74 (@HeckeWeil.Money.NormLemma.tiass _ q59 q67) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q68 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q59 q67)))
   have q450 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q449)
   have q451 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q440 q450
   have q452 := HeckeWeil.Money.NormLemma.tr _ _ _ q451 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q39 q84) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q39 q84)))
   have q453 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q90) q452
   have q454 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 199 0)
   have q455 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q454 (@HeckeWeil.Money.NormLemma.tr _ _ q96 (@HeckeWeil.Money.NormLemma.tiass q84 q39 q90) (@HeckeWeil.Money.NormLemma.co₂ _ q84 q84 _ q93 (@HeckeWeil.Money.NormLemma.rr q84)
     (@HeckeWeil.Money.NormLemma.ticomm q39 q90)))
   have q456 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q90) q455
   have q457 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q90 _) q456
   have q458 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
   have q459 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
   have q460 := HeckeWeil.Money.NormLemma.tr _ _ _ q459 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
   have q461 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q460
   have q462 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
   have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q461 q462)
   have q464 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q40 (@HeckeWeil.Money.NormLemma.co₂ _ q39 q39 _ _ (@HeckeWeil.Money.NormLemma.rr q39) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q39 _)) q463
   have q465 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q464)
   have q466 := HeckeWeil.Money.NormLemma.tr _ _ _ q465 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q467 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q39 * 100) (1 / 3)))) _ q458 q466
   have q468 := HeckeWeil.Money.Translate.r_le q37 (seedErrV u) _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q453 q457) q467
   have q472 := HeckeWeil.Money.payLeft _ _ _ q418 _ (@HeckeWeil.Money.payRight 24576 q266 _ q83 q85 (@HeckeWeil.Money.payLeaf 0 24576 q85))
   let q473 := q99 + q436
   have q474 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q473 _ q472)
   have q475 := HeckeWeil.Money.payLeft 24576 q95 (HeckeWeil.Money.scale 49152 q94) q98 q94 (HeckeWeil.Money.payLeaf 24576 24576 q94)
   have q476 := HeckeWeil.Money.payRight _ _ _ (q86 + q418) _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q475)
   have q477 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q476)
   have q478 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q416 _ q474) q477
   have q483 := fun (q479 : 0 < q100) => have q482 := (fun (q480 : q96 ≤ 0) => have q481 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 199 0 q96) q480 :); (HeckeWeil.Money.absurdLe _ _ q481 q479 :) :);
     (HeckeWeil.Money.refuteLe _ _ q482 :)
   have q487 := HeckeWeil.Money.payLeft _ _ _ q473 _ (@HeckeWeil.Money.payRight 24576 q418 _ q86 q91 (@HeckeWeil.Money.payRight 24576 q149 _ q89 q91 (@HeckeWeil.Money.payLeaf 0 24576 q91)))
   have q488 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q487)
   have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6139904265222493 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 30711808 24576 q51)
   have q490 := HeckeWeil.Money.payLeft _ _ _ q381 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q489)
   let q491 := q92 + q473
   let q492 := q491 + q286
   have q493 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q490)
   have q499 := fun (q494 : 0 < q96) (q495 : 0 ≤ q84) => have q498 := (fun (q496 : q93 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q495 q496) q494 :); (HeckeWeil.Money.refuteLe _ _ q498 :)
   have q503 := HeckeWeil.Money.payLeft 30711808 (q379 + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) q380 q374 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payRight _ _ _ q379 _ q245)
   let q504 := HeckeWeil.Money.scale 6139904265222493 (Real.log 1) + HeckeWeil.Money.scale 24576 q51
   let q505 := q299 + q504
   have q506 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q505 _ q503)
   have q507 := HeckeWeil.Money.payLeft _ _ _ q381 _ (@HeckeWeil.Money.payRight 30711808 q504 _ q299 q51 (@HeckeWeil.Money.payRight 30711808 _ _ _ q51 (@HeckeWeil.Money.payLeaf 24576 30711808 q51)))
   have q508 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q507)
   have q509 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q492 _ q506) q508
   have q510 := HeckeWeil.Money.payRight _ _ _ q505 _ (@HeckeWeil.Money.payLeft 30711808 _ q47 q374 q46 (@HeckeWeil.Money.payLeft 30711808 q379 _ _ q46 (@HeckeWeil.Money.payLeaf 8192 30711808 q46)))
   have q511 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q510)
   have q517 := fun (q512 : 0 < q93) (q513 : 0 ≤ q90) => have q516 := (fun (q514 : q39 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q513 q514) q512 :); (HeckeWeil.Money.refuteLe _ _ q516 :)
   have q518 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q87) (Real.sqrt_nonneg q39)
   have q522 := HeckeWeil.Money.payRight _ _ _ q284 _ (@HeckeWeil.Money.payLeft 6144 q114 _ q117 q113 (@HeckeWeil.Money.payLeaf 6144 6144 q113))
   have q523 := HeckeWeil.Money.payLeft 6144 (q284 + q118) q285 q279 q113 q522
   let q524 := q47 + q374
   let q525 := q255 + q504 + q524
   let q526 := q525 + q371
   have q527 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payRight _ _ _ q491 _ q523)
   have q528 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 142585204 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 6144 6144 q48)
   have q529 := HeckeWeil.Money.payLeft _ _ _ q524 _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q528)
   have q530 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q529)
   have q531 := HeckeWeil.Money.payRight _ _ _ q284 _ (@HeckeWeil.Money.payRight 6144 q117 _ q114 q116 (@HeckeWeil.Money.payLeaf 6144 6144 q116))
   have q532 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q531)
   have q536 := HeckeWeil.Money.payLeaf 173123933 30699520 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q536
   have q538 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q432 _ q537)
   let q539 := q114 + HeckeWeil.Money.scale 12288 q116
   have q540 := HeckeWeil.Money.payLeft _ _ _ (q111 + q539 + q279) _ (HeckeWeil.Money.payRight _ _ _ q92 _ q538)
   have q541 := HeckeWeil.Money.payLeft _ _ _ q539 _ (@HeckeWeil.Money.payRight 30699520 q110 _ q108 q109 (@HeckeWeil.Money.payLeaf 30699520 30699520 q109))
   have q542 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q541)
   have q543 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q526 _ q540) (HeckeWeil.Money.payRight _ _ _ q526 _ q542)
   have q544 := HeckeWeil.Money.payLeft _ _ _ q279 _ (@HeckeWeil.Money.payLeft 30699520 q111 _ q539 q107 (@HeckeWeil.Money.payLeft 30699520 q108 _ q110 q107 (@HeckeWeil.Money.payLeaf 30699520 30699520 q107)))
   let q545 := q92 + (q99 + (q432 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 173123933 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))))
   have q546 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payRight _ _ _ q545 _ q544)
   let q548 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q105)
   let q550 := q40 ^ HeckeWeil.Money.NormLemma.qp 8 9
   have q555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q106) _ (HeckeWeil.Money.payLeaf 0 1 q548)
   let q556 := HeckeWeil.Money.scale 1 q48
   let q557 := HeckeWeil.Money.scale 1 q39
   let q558 := HeckeWeil.Money.scale 1 q550
   let q559 := q557 + q558
   have q560 := HeckeWeil.Money.payRight _ _ _ q559 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q555)
   let q561 := HeckeWeil.Money.scale 0 q548
   have q562 := HeckeWeil.Money.payLeft _ _ _ q561 _ (HeckeWeil.Money.payLeaf 1 1 q106)
   have q563 := HeckeWeil.Money.payRight _ _ _ q559 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q562)
   have q565 := HeckeWeil.Money.payRight _ _ _ q557 _ (HeckeWeil.Money.payLeaf 0 1 q550)
   let q566 := HeckeWeil.Money.scale 2 q106 + q561
   let q567 := q556 + q566
   have q568 := HeckeWeil.Money.payLeft _ _ _ q566 _ (HeckeWeil.Money.payLeaf 1 1 q48)
   have q569 := HeckeWeil.Money.payRight 1 q567 (HeckeWeil.Money.scale 2 q48 + q566) (q557 + HeckeWeil.Money.scale 0 q550) q48 q568
   have q578 := fun (q547 : q548 = q106) (q549 : q550 ≤ q48) (q551 : q48 ≤ q39) (q552 : 0 < q550) (q553 : q39 ≤ q548) => have q564 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q563 (HeckeWeil.Money.weakenEq _ _ q547) :);
     have q570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q565) q569 q549 :); have q571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q569 (@HeckeWeil.Money.payLeft 1 _ _ q567 q39
     (@HeckeWeil.Money.payLeft 1 q557 _ _ q39 (@HeckeWeil.Money.payLeaf 1 1 q39))) q551 :); have q572 := (HeckeWeil.Money.stepLL _ _ _ q564 (HeckeWeil.Money.stepLL _ _ _ q570 q571) :); have q573 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1 q559 _ _ q39 (@HeckeWeil.Money.payLeft 1 q557 _ q558 q39 (@HeckeWeil.Money.payLeaf 1 1 q39))) q560 q553 :); have q577 := (fun (q554 : q106 ≤ 0) => have q574 := (HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q106 _ (@HeckeWeil.Money.payRight 1 _ q567 _ q106 (HeckeWeil.Money.payRight _ _ _ q556 _ q562)) (@HeckeWeil.Money.payZero 1 _) q554) q573 :); have q575 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q550 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ q567 q550 (@HeckeWeil.Money.payRight 1 _ q558 _ q550 (HeckeWeil.Money.payLeaf 0 1 q550))) q552) q574 :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q572 q575) :) :); (HeckeWeil.Money.refuteLe _ _ q577 :)
   have q579 := HeckeWeil.Money.NormLemma.ticomm q105 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q580 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q581 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q582 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) (10 ^ 1)
   have q583 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
   have q584 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
   have q585 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
   have q586 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q584 q585
   have q587 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q583 q586)
   have q588 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q587) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
   have q589 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q588
   have q590 := HeckeWeil.Money.NormLemma.tr _ _ _ q589 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
   have q591 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q582 q590)
   have q592 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q40 (@HeckeWeil.Money.NormLemma.co₂ _ q39 q39 _ _ (@HeckeWeil.Money.NormLemma.rr q39) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q39 _)) q591
   have q593 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q592 (HeckeWeil.Money.NormLemma.rr q48)
   have q594 := HeckeWeil.Money.Translate.yes _ _ q593 (@And.left _ _ (@R_bounds u))
   have q596 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q105 q105
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q105)))
   have q597 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q38) q596
   have q598 := HeckeWeil.Money.Translate.yes _ _ q597 (Param.r_eq u.base)
   have q599 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q306 q340) (HeckeWeil.Money.weakenEq _ _ q598)
   have q602 := HeckeWeil.Money.payLeft _ _ _ q370 _ (@HeckeWeil.Money.payRight 12288 q62 _ q144 _ (@HeckeWeil.Money.payLeft 12288 _ _ q61 _ (@HeckeWeil.Money.payLeaf 12288 12288 _)))
   let q603 := HeckeWeil.Money.scale 61399040 q107 + q110
   let q604 := q603 + q539
   let q605 := q545 + (q604 + q279)
   have q606 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payRight _ _ _ q525 _ q602)
   let q607 := q145 + q370
   let q608 := q525 + q607 + q605
   have q609 := HeckeWeil.Money.payScale 3 4096 q608 (q526 + q605) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q606
   have q610 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payLeft 19479 q255 _ q504 _ (@HeckeWeil.Money.payRight 19479 _ _ q49 _ (@HeckeWeil.Money.payLeaf 142585204 19479 _)))
   have q611 := HeckeWeil.Money.payLeft _ _ _ q605 _ (HeckeWeil.Money.payLeft _ _ _ q607 _ q610)
   let q612 := q49 + HeckeWeil.Money.scale 142604683 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q504 + q524 + q607 + q605
   have q613 := HeckeWeil.Money.payScale 3 6493 q608 q612 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q611
   have q614 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
   have q618 := HeckeWeil.Money.payLeaf 99351 142505332 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q619 := HeckeWeil.Money.payLeft _ _ _ q504 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q618)
   have q620 := HeckeWeil.Money.payLeft _ _ _ q607 _ (HeckeWeil.Money.payLeft _ _ _ q524 _ q619)
   let q621 := q49 + HeckeWeil.Money.scale 99351 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q622 := q621 + q504
   let q623 := q622 + q524 + q607
   let q624 := q623 + q605
   have q625 := HeckeWeil.Money.payScale 7492 19021 q624 q612 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q605 _ q620)
   have q626 := HeckeWeil.Money.payLeaf 24576 30687232 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q627 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q278 _ q626)
   have q628 := HeckeWeil.Money.payRight _ _ _ q545 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q627)
   let q629 := q278 + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log
     (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q630 := q604 + q629
   let q631 := q545 + q630
   have q632 := HeckeWeil.Money.payScale 7492 4096 q624 (q623 + q631) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q623 _ q628)
   have q633 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q634 := HeckeWeil.Money.payLeft _ _ _ q607 _ (@HeckeWeil.Money.payRight 24576 _ q524 q622 q43 (@HeckeWeil.Money.payRight 24576 _ q374 q47 q43 (@HeckeWeil.Money.payRight 24576 q44 q134 q373 q43
     (HeckeWeil.Money.payLeaf 24576 24576 q43))))
   have q635 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 173123933 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (HeckeWeil.Money.payLeaf 0 24576 q101)
   have q636 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q635)
   let q637 := q47 + (q373 + q44)
   let q638 := q622 + q637
   let q639 := q638 + q607
   have q640 := HeckeWeil.Money.payRight _ _ _ q639 _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q636)
   have q643 := HeckeWeil.Money.payRight _ _ _ q603 _ (@HeckeWeil.Money.payRight 6144 q117 _ q114 q116 (@HeckeWeil.Money.payLeaf 6144 6144 q116))
   let q644 := q92 + (q99 + (q102 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 173123933 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))))
   have q645 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q643)
   have q646 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q40 (@HeckeWeil.Money.NormLemma.co₂ _ q39 q39 _ _ (@HeckeWeil.Money.NormLemma.rr q39) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q39 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
   have q647 := HeckeWeil.Money.NormLemma.tr _ _ _ q646 (HeckeWeil.Money.NormLemma.rpnat q40 4999)
   have q648 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q39 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q647
   have q649 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q33) q648
   have q650 := HeckeWeil.Money.NormLemma.tr _ _ _ q649 (HeckeWeil.Money.NormLemma.ticomm q33 q112)
   have q651 := HeckeWeil.Money.Translate.r_le _ _ _ _ q650 (HeckeWeil.Money.NormLemma.rr q34)
   have q652 := HeckeWeil.Money.Translate.yes _ _ q651 (@And.left _ _ (@seedGrid_boundsV u))
   have q654 := HeckeWeil.Money.payLeaf 0 173123933 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q654
   have q656 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q655)
   let q657 := q603 + q118 + q629
   have q658 := HeckeWeil.Money.payLeft _ _ _ q657 _ (HeckeWeil.Money.payRight _ _ _ q92 _ q656)
   let q659 := q138 + q58 + q62
   let q660 := q659 + q370
   have q661 := HeckeWeil.Money.payRight _ _ _ (q638 + q660) _ q658
   have q662 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payRight 173123933 q504 _ q621 _ (@HeckeWeil.Money.payLeft 173123933 _ _ _ _ (@HeckeWeil.Money.payLeaf 6139904265222493 173123933 _)))
   let q663 := q92 + (q99 + (q102 + (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))))
   have q664 := HeckeWeil.Money.payLeft _ _ _ (q663 + q657) _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q662)
   have q665 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q671 := fun (q666 : 0 < q106) (q667 : 0 ≤ q105) => have q670 := (fun (q668 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q668 q667) q666 :);
     (HeckeWeil.Money.refuteLe _ _ q670 :)
   have q680 := fun (q672 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q673 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q675 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q672 :);
     have q676 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q673 :); have q679 := (fun (q674 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q677 := (HeckeWeil.Money.stepTL _ _ _ q676
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q674) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q675 q677) :) :); (HeckeWeil.Money.refuteLe _ _ q679 :)
   have q681 := HeckeWeil.Money.protectCut _ q680 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q684 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payLeaf 30699520 30699520 q107)
   have q685 := HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q684)
   have q686 := HeckeWeil.Money.payRight _ _ _ (q621 + (HeckeWeil.Money.scale 6139904438346426 (Real.log 1) + HeckeWeil.Money.scale 24576 q51) + q637 + q660) _ (HeckeWeil.Money.payRight _ _ _ q663 _ q685)
   have q687 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6139904438346426 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 24576 30699520 q51)
   have q688 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q621 _ q687)
   let q689 := q119 + q629
   let q690 := q663 + q689
   have q691 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q660 _ q688)
   have q695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q548) _ (HeckeWeil.Money.payLeaf 0 1 q106)
   have q696 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q106) _ (HeckeWeil.Money.payLeaf 1 1 q548)
   have q701 := fun (q692 : q548 = q106) (q693 : q548 ≤ q39) => have q697 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q557 _ q695) (HeckeWeil.Money.payRight _ _ _ q557 _ q696) (HeckeWeil.Money.flipEq _ _ q692) :);
     have q700 := (fun (q694 : q39 < q106) => have q698 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q548 q39 (HeckeWeil.Money.payRight _ _ _ q557 _ q696) (@HeckeWeil.Money.payLeft 1 q557 _ _ q39
     (@HeckeWeil.Money.payLeaf 1 1 q39)) q693) (@HeckeWeil.Money.payLt 0 _ _ _ q39 q106 (@HeckeWeil.Money.payLeft 1 q557 _ _ q39 (@HeckeWeil.Money.payLeaf 1 1 q39)) (HeckeWeil.Money.payRight _ _ _ q557 _ q695) q694) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q697 q698) :) :); (HeckeWeil.Money.refuteLt _ _ q700 :)
   have q702 := HeckeWeil.Money.DB.rpPos _ q105 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q703 := HeckeWeil.Money.DB.logPosLe _ _ q702 (HeckeWeil.Money.flipEq _ _ q598)
   have q704 := HeckeWeil.Money.protectCut _ q701 (HeckeWeil.Money.DB.rpLog _ _ _ q579 q580) q703
   let q706 := HeckeWeil.Money.scale 6139904438346426 (Real.log 1) + q52
   let q707 := q621 + q706 + q637
   have q708 := HeckeWeil.Money.payRight _ _ _ q707 _ (@HeckeWeil.Money.payRight 6144 _ q370 q659 q72 (@HeckeWeil.Money.payRight 6144 q78 q362 q315 q72 (@HeckeWeil.Money.payLeft 6144 q73 q357 q77 q72
     (HeckeWeil.Money.payLeaf 6144 6144 q72))))
   have q709 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payLeft 6144 q621 _ q706 _ (@HeckeWeil.Money.payRight 6144 _ _ q49 _ (@HeckeWeil.Money.payLeaf 99351 6144 _)))
   let q710 := q315 + q78
   let q711 := q659 + q710
   have q712 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q711 _ q709)
   let q713 := q49 + HeckeWeil.Money.scale 105495 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q714 := q713 + q706 + q637
   have q715 := HeckeWeil.Money.payScale 6144 1 (q707 + q711 + q690) (q714 + q711 + q690) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q712
   have q716 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q715 (@HeckeWeil.Money.payLeft 6144 _ _ q690 q56 (@HeckeWeil.Money.payRight 6144 q711 _ q714 q56 (@HeckeWeil.Money.payLeft 6144 q659 q63 q710 q56
     (HeckeWeil.Money.payLeft _ _ _ q62 _ q132))))
   have q717 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q55) 1
   let q720 := HeckeWeil.Money.scale 2 q66
   let q722 := HeckeWeil.Money.scale 2 q55
   let q723 := HeckeWeil.Money.scale 0 q67
   have q724 := HeckeWeil.Money.payLeft _ _ _ (q720 + q723) _ (HeckeWeil.Money.payLeaf 2 2 q55)
   have q725 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q55) _ (@HeckeWeil.Money.payLeft 2 q720 _ q723 q66 (@HeckeWeil.Money.payLeaf 2 2 q66))
   have q731 := fun (q718 : q67 = q67) (q719 : q720 < q67) => have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q722 q67 (@HeckeWeil.Money.payRight 2 _ _ q720 q67 (@HeckeWeil.Money.payLeaf 0 2 q67)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q724 q725) (HeckeWeil.Money.weakenEq _ _ q718) :); have q727 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q66 q725) (@HeckeWeil.Money.payRight 1 _ _ _ q67
     (@HeckeWeil.Money.payRight 1 q723 _ q720 q67 (@HeckeWeil.Money.payLeaf 0 1 q67))) q719 :); have q730 := (fun (q721 : q722 ≤ q67) => have q728 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q55
     (@HeckeWeil.Money.payLeft 2 q722 _ _ q55 (HeckeWeil.Money.payLeaf 2 2 q55))) (@HeckeWeil.Money.payRight 1 _ _ q722 q67 (@HeckeWeil.Money.payRight 1 _ _ q720 q67 (@HeckeWeil.Money.payLeaf 1 1 q67))) q721 :);
     have q729 := (HeckeWeil.Money.stepLT _ _ _ q726 (HeckeWeil.Money.stepTL _ _ _ q727 q728) :); (HeckeWeil.Money.crash _ q729 :) :); (HeckeWeil.Money.refuteLe _ _ q730 :)
   let q733 := Real.log q66
   let q734 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q733
   have q739 := fun (q732 : q734 < q72) (q735 : 0 < q67) => have q738 := (fun (q736 : q67 ≤ q720) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q67 q72 (HeckeWeil.Money.Bridge.right q67) _ q720 q734
     (@HeckeWeil.Money.Bridge.dyadic _ q66 q733 (@HeckeWeil.Money.Bridge.right q66) 1) q735 q736) q732 :); (HeckeWeil.Money.refuteLe _ _ q738 :)
   let q742 := q51 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q748 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q115)
   let q753 := Real.log q65
   let q755 := Real.log (P u ^ 200000000)
   let q756 := Real.log q36
   let q758 := Real.log (q38 ^ 100)
   let q759 := Real.log (P u)
   have q777 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q56) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q57)
   let q778 := HeckeWeil.Money.scale 40960000 q753 + HeckeWeil.Money.scale 40960000 q756
   let q779 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349974058762240000 q51
   let q780 := HeckeWeil.Money.scale 204800000000 q46 + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q781 := q779 + q780
   have q782 := HeckeWeil.Money.payRight _ _ _ q781 _ (HeckeWeil.Money.payLeft _ _ _ q778 _ q777)
   let q783 := HeckeWeil.Money.scale 40960000 q48
   let q784 := HeckeWeil.Money.scale 819200000000000000 q39 + q783
   let q785 := HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1 + q784
   let q786 := HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000 q759
   let q787 := q785 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)))
   let q788 := HeckeWeil.Money.scale 40960000 q733
   let q789 := HeckeWeil.Money.scale 40960000 q72
   let q790 := q788 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q789)
   let q791 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 q107
   let q792 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q791
   let q793 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 q109
   let q794 := HeckeWeil.Money.scale 40960000 q113
   let q795 := q793 + q794
   let q796 := q792 + q795
   let q797 := HeckeWeil.Money.scale 40960000 q116
   let q798 := HeckeWeil.Money.scale 40960000 q748
   let q799 := q797 + q798
   let q800 := q799 + (HeckeWeil.Money.scale 40960000 q755 + HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q801 := HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000 q121
   let q802 := HeckeWeil.Money.scale 8192000000000000 q758
   let q803 := q801 + q802 + (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   let q804 := q800 + q803
   let q805 := q790 + q796 + q804
   have q806 := HeckeWeil.Money.payLeft _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q782)
   have q807 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 q57) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q56)
   have q808 := HeckeWeil.Money.payRight _ _ _ q781 _ (HeckeWeil.Money.payLeft _ _ _ q778 _ q807)
   have q809 := HeckeWeil.Money.payLeft _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q808)
   have q811 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q756) _ (HeckeWeil.Money.payLeaf 0 40960000 q753)
   let q812 := HeckeWeil.Money.scale 81920000 q56 + HeckeWeil.Money.scale 81920000 q57
   have q813 := HeckeWeil.Money.payRight _ _ _ q781 _ (HeckeWeil.Money.payRight _ _ _ q812 _ q811)
   have q814 := HeckeWeil.Money.payLeft _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q813)
   have q815 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q753) _ (HeckeWeil.Money.payLeaf 0 40960000 q756)
   have q816 := HeckeWeil.Money.payRight _ _ _ q781 _ (HeckeWeil.Money.payRight _ _ _ q812 _ q815)
   have q817 := HeckeWeil.Money.payLeft _ _ _ q805 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q816)
   have q819 := HeckeWeil.Money.payRight _ _ _ q790 _ (@HeckeWeil.Money.payRight 40960000 _ q795 q792 q113 (@HeckeWeil.Money.payRight 40960000 _ q794 q793 q113 (@HeckeWeil.Money.payLeaf 0 40960000 q113)))
   let q820 := q812 + (HeckeWeil.Money.scale 0 q753 + HeckeWeil.Money.scale 0 q756)
   let q821 := q787 + (q781 + q820)
   have q822 := HeckeWeil.Money.payRight _ _ _ q821 _ (HeckeWeil.Money.payLeft _ _ _ q804 _ q819)
   have q823 := HeckeWeil.Money.payLeft _ _ _ q820 _ (@HeckeWeil.Money.payRight 204800000000 q780 _ q779 q46 (@HeckeWeil.Money.payLeft 204800000000 _ _ _ q46 (@HeckeWeil.Money.payLeaf 204800000000 204800000000 q46)))
   let q824 := HeckeWeil.Money.scale 0 q113
   let q825 := q790 + (q792 + (q793 + q824))
   let q826 := q825 + q804
   have q827 := HeckeWeil.Money.payLeft _ _ _ q826 _ (HeckeWeil.Money.payRight _ _ _ q787 _ q823)
   let q828 := HeckeWeil.Money.scale 409600000000 q46
   let q829 := q779 + (q828 + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) + q820
   let q830 := q787 + q829 + q826
   have q831 := HeckeWeil.Money.payScale 40960000 5000 (q821 + q826) q830 q46 q827
   have q834 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 0 8192000000000000 q759)
   have q835 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q834
   have q836 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q785 _ q835)
   let q837 := HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 q759
   let q838 := q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))
   let q839 := q785 + q838 + q829
   have q840 := HeckeWeil.Money.payScale 40960000 200000000 (q839 + q826) q830 q759 (HeckeWeil.Money.payLeft _ _ _ q826 _ q836)
   have q841 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q755)
   have q842 := HeckeWeil.Money.payLeft _ _ _ q803 _ (HeckeWeil.Money.payRight _ _ _ q799 _ q841)
   have q843 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payRight _ _ _ q825 _ q842)
   have q845 := HeckeWeil.Money.payLeft _ _ _ q829 _
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q785 q838 _
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q784 _
     (@HeckeWeil.Money.payLeaf 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 278759314967694823520114838944644694904349973853962240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q846 := HeckeWeil.Money.scale 81920000 q755
   let q847 := q825 + (q799 + (q846 + HeckeWeil.Money.scale 27875931496769482352011483894464469490434997385396224000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q803)
   let q848 := HeckeWeil.Money.scale 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1 + q784
   let q849 := q848 + q838 + q829
   let q850 := q849 + q847
   have q851 := HeckeWeil.Money.payScale 27875931496769482352011483894464469490434997385396224000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q850 (q839 + q847) 1
     (HeckeWeil.Money.payLeft _ _ _ q847 _ q845)
   have q852 := HeckeWeil.Money.payLeaf 27875931496769482352011483894464469490434997385396224000000000000 27875931496769482352011483894464469490434997385396224000000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q853 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q759) _ q852
   have q854 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q853
   have q855 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q848 _ q854)
   have q856 := HeckeWeil.Money.payScale 27875931496769482352011483894464469490434997385396224000000000000 1 q850 (q848 + (HeckeWeil.Money.scale 55751862993538964704022967788928938980869994770792448000000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 q759 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))) + q829 + q847)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q847 _ q855)
   have q858 := HeckeWeil.Money.payLeaf 27875931496769482352011483894464469490434997385396224000000000000 27875931496769482352011483894464469490434997385396224000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q859 := HeckeWeil.Money.payRight _ _ _ q799 _ (HeckeWeil.Money.payRight _ _ _ q846 _ q858)
   have q860 := HeckeWeil.Money.payRight _ _ _ q825 _ (HeckeWeil.Money.payLeft _ _ _ q803 _ q859)
   have q862 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1) _
     (@HeckeWeil.Money.payLeft 819200000000000000 q390 _ q783 q39 (@HeckeWeil.Money.payLeaf 0 819200000000000000 q39))
   have q863 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payLeft _ _ _ q838 _ q862)
   let q864 := q846 + HeckeWeil.Money.scale 55751862993538964704022967788928938980869994770792448000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q865 := q799 + q864
   let q866 := q825 + (q865 + q803)
   let q867 := HeckeWeil.Money.scale 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1 + (q390 + q783)
   let q868 := q867 + q838 + q829
   have q869 := HeckeWeil.Money.payScale 8192000000000000 100 (q868 + q866) (q849 + q866) q39 (HeckeWeil.Money.payLeft _ _ _ q866 _ q863)
   have q870 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
     (@HeckeWeil.Money.payRight 8192000000000000 q802 _ q801 q758 (@HeckeWeil.Money.payLeaf 8192000000000000 8192000000000000 q758))
   have q871 := HeckeWeil.Money.payRight _ _ _ q825 _ (HeckeWeil.Money.payRight _ _ _ q865 _ q870)
   have q874 := HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349973853962240000 278759314967694823520114838944644694904349973649162240000 (Real.log 1)
   have q875 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q874
   have q876 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q875)
   let q877 := HeckeWeil.Money.scale 16384000000000000 q758
   let q878 := q801 + q877
   let q879 := q825 + (q865 + (q878 + (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q880 := HeckeWeil.Money.payLeft _ _ _ q879 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q876)
   have q882 := HeckeWeil.Money.payLeaf 0 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q883 := HeckeWeil.Money.payRight _ _ _ q779 _ (HeckeWeil.Money.payRight _ _ _ q828 _ q882)
   let q884 := q867 + (q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947503124480000 (Real.log 1)))
   have q885 := HeckeWeil.Money.payRight _ _ _ q884 _ (HeckeWeil.Money.payLeft _ _ _ q820 _ q883)
   have q886 := HeckeWeil.Money.payLeaf 204800000000 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q887 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q886
   have q888 := HeckeWeil.Money.payRight _ _ _ q865 _ (HeckeWeil.Money.payRight _ _ _ q878 _ q887)
   let q889 := q779 + (q828 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q890 := q889 + q820
   let q891 := q884 + q890
   have q892 := HeckeWeil.Money.payRight _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q825 _ q888)
   let q893 := q825 + (q865 + (q878 + (HeckeWeil.Money.scale 409600000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q894 := q891 + q893
   have q895 := HeckeWeil.Money.payScale 204800000000 1 (q891 + q879) q894 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q892
   have q896 := HeckeWeil.Money.payLeaf 204800000000 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q897 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q896
   have q898 := HeckeWeil.Money.payRight _ _ _ q865 _ (HeckeWeil.Money.payRight _ _ _ q878 _ q897)
   have q899 := HeckeWeil.Money.payRight _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q825 _ q898)
   have q901 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000 409600000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q902 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 557518629935389647040229677889289389808699947503124480000 (Real.log 1)) _ q901
   have q903 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q902)
   have q904 := HeckeWeil.Money.payLeft _ _ _ q893 _ (HeckeWeil.Money.payLeft _ _ _ q890 _ q903)
   have q905 := HeckeWeil.Money.payScale 204800000000 2 q894
     (q867 + (q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115081690000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947503124480000 (Real.log 1))) + q890 + q893) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q904
   have q906 := HeckeWeil.Money.payLeaf 557518629935389647040229677889289389808699947503124480000 204800000000 (Real.log 1)
   have q907 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115081690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q906
   have q908 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q907)
   have q909 := HeckeWeil.Money.payLeft _ _ _ q893 _ (HeckeWeil.Money.payLeft _ _ _ q890 _ q908)
   have q911 := HeckeWeil.Money.payLeaf 0 27875931496769482352011483894464469490434997385396224000000000000 q121
   have q912 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q877 _ q911)
   have q913 := HeckeWeil.Money.payRight _ _ _ q825 _ (HeckeWeil.Money.payRight _ _ _ q865 _ q912)
   let q914 := q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115081690000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1))
   let q915 := q867 + q914
   let q916 := q915 + q890
   let q917 := q278 + q877
   let q918 := q917 + (HeckeWeil.Money.scale 409600000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   let q919 := q865 + q918
   let q920 := q916 + (q825 + q919)
   have q921 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962240000 100000000 q920 (q916 + q893) q121 (HeckeWeil.Money.payRight _ _ _ q916 _ q913)
   have q922 := HeckeWeil.Money.payRight _ _ _ q790 _ (@HeckeWeil.Money.payRight 278759314967694823520114838944644694904349973853962240000 _ _ q792 q109
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 q793 _ q824 q109
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349973853962240000 278759314967694823520114838944644694904349973853962240000 q109)))
   have q923 := HeckeWeil.Money.payRight _ _ _ q916 _ (HeckeWeil.Money.payLeft _ _ _ q919 _ q922)
   let q924 := HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 q109
   let q925 := q792 + (q924 + q824)
   have q926 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962240000 1 q920 (q916 + (q790 + q925 + q919)) q109 q923
   have q929 := HeckeWeil.Money.payLeft _ _ _ q919 _ (@HeckeWeil.Money.payLeft 40960000 _ q790 q925 q733 (@HeckeWeil.Money.payLeft 40960000 _ q788 _ q733 (@HeckeWeil.Money.payLeaf 0 40960000 q733)))
   have q930 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
   let q931 := HeckeWeil.Money.scale 0 q733
   have q932 := HeckeWeil.Money.payRight _ _ _ q931 _ (HeckeWeil.Money.payLeft _ _ _ q789 _ q930)
   have q933 := HeckeWeil.Money.payLeft _ _ _ q919 _ (HeckeWeil.Money.payLeft _ _ _ q925 _ q932)
   have q934 := HeckeWeil.Money.payRight _ _ _ q915 _ (@HeckeWeil.Money.payRight 40960000 q820 _ q889 q753 (@HeckeWeil.Money.payRight 40960000 _ _ q812 q753 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q753
     (HeckeWeil.Money.payLeaf 0 40960000 q753))))
   let q935 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q789
   let q936 := q931 + q935
   let q937 := q936 + q925
   let q938 := q937 + q919
   have q939 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q916 _ q933) (HeckeWeil.Money.payLeft _ _ _ q938 _ q934)
   have q941 := HeckeWeil.Money.payLeaf 204800000000 204800000000 q46
   have q942 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q941
   let q943 := q812 + (HeckeWeil.Money.scale 40960000 q753 + HeckeWeil.Money.scale 0 q756)
   have q944 := HeckeWeil.Money.payLeft _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q779 _ q942)
   have q945 := HeckeWeil.Money.payLeft _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q915 _ q944)
   have q946 := HeckeWeil.Money.payRight _ _ _ q915 _ (@HeckeWeil.Money.payLeft 204800000000 _ q781 q943 _ (@HeckeWeil.Money.payRight 204800000000 _ q780 q779 _ (@HeckeWeil.Money.payRight 204800000000 _ _ _ _ q882)))
   have q947 := HeckeWeil.Money.payRight _ _ _ q915 _ (@HeckeWeil.Money.payLeft 204800000000 q781 _ q943 q51 (@HeckeWeil.Money.payLeft 204800000000 q779 _ q780 q51
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349974058762240000 204800000000 q51)))
   have q948 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q938 _ q946) (HeckeWeil.Money.payLeft _ _ _ q938 _ q947)
   have q950 := HeckeWeil.Money.payLeft _ _ _ q918 _ (@HeckeWeil.Money.payLeft 40960000 _ q799 q864 q116 (@HeckeWeil.Money.payLeft 40960000 _ q797 q798 q116 (@HeckeWeil.Money.payLeaf 0 40960000 q116)))
   let q951 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349974263562240000 q51 + q780
   let q952 := q951 + q943
   let q953 := q915 + q952
   have q954 := HeckeWeil.Money.payRight _ _ _ q953 _ (HeckeWeil.Money.payRight _ _ _ q937 _ q950)
   have q955 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payRight 40960000 _ _ q792 q113 (@HeckeWeil.Money.payRight 40960000 q824 q794 q924 q113 (@HeckeWeil.Money.payLeaf 0 40960000 q113)))
   let q956 := HeckeWeil.Money.scale 0 q116
   let q957 := q956 + q798 + q864 + q918
   have q958 := HeckeWeil.Money.payRight _ _ _ q953 _ (HeckeWeil.Money.payLeft _ _ _ q957 _ q955)
   have q959 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q48)
   have q960 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1) _ q959
   have q961 := HeckeWeil.Money.payLeft _ _ _ q952 _ (HeckeWeil.Money.payLeft _ _ _ q914 _ q960)
   let q962 := q936 + (q792 + (q924 + q794))
   have q963 := HeckeWeil.Money.payLeft _ _ _ (q962 + q957) _ q961
   have q965 := HeckeWeil.Money.payLeft _ _ _ q918 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q864 q748 (@HeckeWeil.Money.payRight 40960000 _ q798 q956 q748 (@HeckeWeil.Money.payLeaf 0 40960000 q748)))
   let q966 := q390 + HeckeWeil.Money.scale 81920000 q48
   let q967 := HeckeWeil.Money.scale 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1 + q966
   have q968 := HeckeWeil.Money.payRight _ _ _ (q967 + q914 + q952) _ (HeckeWeil.Money.payRight _ _ _ q962 _ q965)
   have q969 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115081690000 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q970 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1)) _ q969
   have q971 := HeckeWeil.Money.payRight _ _ _ q967 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q970)
   let q972 := HeckeWeil.Money.scale 0 q748
   have q973 := HeckeWeil.Money.payLeft _ _ _ (q962 + (q956 + q972 + q864 + q918)) _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q971)
   have q974 := HeckeWeil.Money.payLeft _ _ _ q918 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q864 q116 (@HeckeWeil.Money.payLeft 40960000 q956 q797 q972 q116 (@HeckeWeil.Money.payLeaf 0 40960000 q116)))
   let q975 := q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115122650000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1))
   let q976 := q967 + q975 + q952
   have q977 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payRight _ _ _ q962 _ q974)
   have q981 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 _ q792 q795 _
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 _ _ q791 _ (@HeckeWeil.Money.payLeaf 0 278759314967694823520114838944644694904349973853962240000 _)))
   let q982 := q797 + q972
   let q983 := q982 + q864
   let q984 := q983 + q918
   have q985 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q984 _ q981)
   have q986 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payRight 278759314967694823520114838944644694904349973853962240000 q795 _ q792 q109
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 q793 q924 q794 q109
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349973853962240000 278759314967694823520114838944644694904349973853962240000 q109)))
   have q987 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q984 _ q986)
   have q988 := HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349973853962240000 278759314967694823520114838944644694904349973853962240000 q107
   have q989 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q988
   have q990 := HeckeWeil.Money.payRight _ _ _ q936 _ (HeckeWeil.Money.payLeft _ _ _ q795 _ q989)
   have q991 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q984 _ q990)
   have q993 := HeckeWeil.Money.payLeft _ _ _ q952 _
     (@HeckeWeil.Money.payLeft 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820686354145972090874602313393279589873261585772106677667508 _ q967 q975 _
     (@HeckeWeil.Money.payLeft 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820686354145972090874602313393279589873261585772106677667508 _ _ q966 _
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349974058762240000 1932080812041092821817915948725332380382049668781812285439999999999999999999999999999999999999999999999999827820686354145972090874602313393279589873261585772106677667508 _)))
   let q994 := q936 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 q107 + q795)
   let q995 := q994 + q984
   let q996 := HeckeWeil.Money.scale 278759314967694823520114838944644694904349974058762240000 1 + q966
   let q997 := q996 + q975 + q952 + q995
   have q998 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962239999999999999999999999999999999999999999999999999999975158084887338908107181446012609043368903947711119911510268 6931 q997 (q976 + q995) 1
     (HeckeWeil.Money.payLeft _ _ _ q995 _ q993)
   have q999 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607828115122650000 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111199115102680000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1000 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1)) _ q999
   have q1001 := HeckeWeil.Money.payRight _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q1000)
   have q1002 := HeckeWeil.Money.payLeft _ _ _ q995 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q1001)
   let q1003 := q996 + (q837 + (HeckeWeil.Money.scale 5575186299353896470402296778892893898086999477079244799999999999999999999999999999999999999999999999999999503197936457723962470686535181243671188416519719027230225330000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1))) + q952 + q995
   have q1004 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962239999999999999999999999999999999999999999999999999999975158084887338908107181446012609043368903947711119911510268 10000 q997 q1003 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1002
   have q1006 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111199524743640000 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705481690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1007 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1)) _ q1006
   have q1008 := HeckeWeil.Money.payRight _ _ _ q996 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q1007)
   have q1009 := HeckeWeil.Money.payLeft _ _ _ q995 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q1008)
   let q1010 := q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111199524743640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1))
   let q1011 := q996 + q1010 + q952 + q995
   have q1012 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962239999999999999999999999999999999999999999999999999999975161708758433488139887207505515323749937704260782770548169 10000 q1011 q1003 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1009
   have q1013 := HeckeWeil.Money.payLeft _ _ _ q952 _
     (@HeckeWeil.Money.payLeft 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 q996 _ q1010 _
     (@HeckeWeil.Money.payLeft 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 _ _ q966 _
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349974058762240000 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 _)))
   let q1014 := HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827821243872775907480521642543071168879263070285720224202147508 1 + q966
   let q1015 := q1014 + q1010 + q952
   let q1016 := q1015 + q995
   have q1017 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962239999999999999999999999999999999999999999999999999999975161708758433488139887207505515323749937704260782770548169 6932 q1011 q1016 1
     (HeckeWeil.Money.payLeft _ _ _ q995 _ q1013)
   have q1020 := HeckeWeil.Money.payRight _ _ _ q1015 _ (@HeckeWeil.Money.payRight 204800000000 _ q984 q994 _ (@HeckeWeil.Money.payRight 204800000000 _ q918 q983 _ (@HeckeWeil.Money.payRight 204800000000 _ _ q917 _ q887)))
   let q1021 := q994 + (q983 + (q917 + (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q1022 := q1015 + q1021
   have q1023 := HeckeWeil.Money.payScale 50000000 4096 q1022 q1016 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1020
   have q1024 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111199524743640000 951100000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1025 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1)) _ q1024
   have q1026 := HeckeWeil.Money.payRight _ _ _ q1014 _ (HeckeWeil.Money.payRight _ _ _ q837 _ q1025)
   have q1027 := HeckeWeil.Money.payLeft _ _ _ q1021 _ (HeckeWeil.Money.payLeft _ _ _ q952 _ q1026)
   let q1028 := q837 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111200475843640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1))
   have q1029 := HeckeWeil.Money.payScale 50000000 19022 q1022 (q1014 + q1028 + q952 + q1021) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1027
   have q1031 := HeckeWeil.Money.payLeft _ _ _ q1021 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q952 q48 (@HeckeWeil.Money.payLeft 40960000 _ q1014 q1028 q48 (@HeckeWeil.Money.payRight 40960000 _ q966 _ q48 q959)))
   have q1032 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827821243872775907480521642543071168879263070285720224202147508 1) _
     (@HeckeWeil.Money.payLeft 40960000 q390 _ q783 q39 (@HeckeWeil.Money.payLeaf 0 40960000 q39))
   have q1033 := HeckeWeil.Money.payLeft _ _ _ q952 _ (HeckeWeil.Money.payLeft _ _ _ q1028 _ q1032)
   have q1035 := HeckeWeil.Money.payLeaf 8192000000000000 8192000000000000 q758
   have q1036 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
     (HeckeWeil.Money.payRight _ _ _ q278 _ q1035)
   have q1037 := HeckeWeil.Money.payRight _ _ _ q994 _ (HeckeWeil.Money.payRight _ _ _ q983 _ q1036)
   let q1038 := HeckeWeil.Money.scale 40960000 q39 + q783
   let q1039 := HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827821243872775907480521642543071168879263070285720224202147508 1 + q1038
   have q1040 := HeckeWeil.Money.payRight _ _ _ (q1039 + q1028 + q952) _ q1037
   let q1041 := q278 + q802 + (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   have q1042 := HeckeWeil.Money.payLeft _ _ _ (q994 + (q983 + q1041)) _ (@HeckeWeil.Money.payLeft 8192000000000000 _ _ q952 q759 (@HeckeWeil.Money.payRight 8192000000000000 q1028 _ q1039 q759
     (@HeckeWeil.Money.payLeft 8192000000000000 q837 q786 _ q759 q834)))
   have q1044 := HeckeWeil.Money.payRight _ _ _ q994 _ (@HeckeWeil.Money.payLeft 40960000 _ q983 q1041 q755 (@HeckeWeil.Money.payRight 40960000 _ q864 q982 q755 (@HeckeWeil.Money.payLeft 40960000 _ q846 _ q755
     (HeckeWeil.Money.payLeaf 40960000 40960000 q755))))
   let q1045 := q1039 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111200475843640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 557518629935389647040229677889289389808699947707924480000 (Real.log 1)))
   have q1046 := HeckeWeil.Money.payRight _ _ _ (q1045 + q952) _ q1044
   have q1047 := HeckeWeil.Money.payRight _ _ _ q1045 _ (@HeckeWeil.Money.payRight 40960000 q943 _ q951 q756 (@HeckeWeil.Money.payRight 40960000 _ q778 q812 q756 (@HeckeWeil.Money.payRight 40960000 _ _ _ q756
     (HeckeWeil.Money.payLeaf 0 40960000 q756))))
   let q1048 := HeckeWeil.Money.scale 40960000 q755 + HeckeWeil.Money.scale 55751862993538964704022967788928938980869994770792448000000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1049 := q994 + (q982 + q1048 + q1041)
   have q1052 := HeckeWeil.Money.payRight _ _ _ q1045 _ (@HeckeWeil.Money.payRight 40960000 _ _ q951 q57 (@HeckeWeil.Money.payLeft 40960000 _ q812 q778 q57 (@HeckeWeil.Money.payRight 40960000 _ _ _ q57
     (HeckeWeil.Money.payLeaf 40960000 40960000 q57))))
   have q1053 := HeckeWeil.Money.payRight _ _ _ q797 _ (HeckeWeil.Money.payLeaf 0 40960000 q748)
   have q1054 := HeckeWeil.Money.payLeft _ _ _ q1041 _ (HeckeWeil.Money.payLeft _ _ _ q1048 _ q1053)
   let q1055 := HeckeWeil.Money.scale 81920000 q56 + HeckeWeil.Money.scale 40960000 q57 + q778
   have q1056 := HeckeWeil.Money.payRight _ _ _ (q1045 + (q951 + q1055)) _ (HeckeWeil.Money.payRight _ _ _ q994 _ q1054)
   have q1058 := HeckeWeil.Money.payRight _ _ _ q1045 _ (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 q951 _ q1055 q51
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 _ _ q780 q51
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349974263562240000 278759314967694823520114838944644694904349973853962240000 q51)))
   let q1059 := q936 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q791 + q795) + (q799 + q1048 + q1041)
   have q1061 := HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349973853962240000 278759314967694823520114838944644694904349973853962240000 (Real.log 1)
   have q1062 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111200475843640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1061
   have q1063 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1062)
   let q1064 := HeckeWeil.Money.scale 557518629935389647040229677889289389808699948117524480000 q51 + q780 + q1055
   have q1065 := HeckeWeil.Money.payLeft _ _ _ q1059 _ (HeckeWeil.Money.payLeft _ _ _ q1064 _ q1063)
   have q1066 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111200475843640000 557518629935389647040229677889289389808699947707924480000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1067 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q1066
   have q1068 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1067)
   have q1069 := HeckeWeil.Money.payLeft _ _ _ q1059 _ (HeckeWeil.Money.payLeft _ _ _ q1064 _ q1068)
   let q1070 := q1039 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751581406392019016461461500355768322978429285811148183768120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))) + q1064
   have q1071 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349973853962240000 2
     (q1039 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751580848873389081071814460126090433689039477111200475843640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))) + q1064 + q1059) (q1070 + q1059) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1069
   have q1072 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1071 (@HeckeWeil.Money.payRight 278759314967694823520114838944644694904349973853962240000 q1059 _ q1070 _
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 _ _ _ _ q981))
   let q1074 := q936 + q796
   have q1075 := HeckeWeil.Money.payRight _ _ _ q1074 _ (@HeckeWeil.Money.payLeft 27875931496769482352011483894464469490434997385396224000000000000 q800 _ q1041 _
     (@HeckeWeil.Money.payRight 27875931496769482352011483894464469490434997385396224000000000000 _ q1048 q799 _ (@HeckeWeil.Money.payRight 27875931496769482352011483894464469490434997385396224000000000000 _ _ _ _ q858)))
   have q1076 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 204800000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q802 _ q911)
   have q1077 := HeckeWeil.Money.payRight _ _ _ q1074 _ (HeckeWeil.Money.payRight _ _ _ q800 _ q1076)
   let q1080 := q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705334840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))
   let q1081 := HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1 + q1038 + q1080
   have q1082 := HeckeWeil.Money.payRight _ _ _ q1081 _ (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349974058762240000 q781 _ q1055 q51
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349974058762240000 q779 _ q780 q51
     (@HeckeWeil.Money.payLeaf 278759314967694823520114838944644694904349974058762240000 278759314967694823520114838944644694904349974058762240000 q51)))
   let q1083 := q1074 + q804
   have q1084 := HeckeWeil.Money.payLeft _ _ _ q1064 _ (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349974058762240000 _ q1039 q1080 _
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349974058762240000 _ _ q1038 _
     (@HeckeWeil.Money.payLeaf 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 278759314967694823520114838944644694904349974058762240000 _)))
   have q1085 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1082) (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1084)
   have q1086 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751581406392019016461461500355768322978429285811148183768120000 35681192315864937410574699384914520947756796679521566720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1087 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q1086
   have q1088 := HeckeWeil.Money.payRight _ _ _ q1039 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1087)
   have q1089 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payLeft _ _ _ q1064 _ q1088)
   let q1090 := q1070 + q1083
   have q1091 := HeckeWeil.Money.payScale 278759314967694823520114838944644694904349974058762240000 128 q1090 (q1039 + q1080 + q1064 + q1083) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1089
   have q1092 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1085 (HeckeWeil.Money.payNeg _ _ _ _ q1091)
   let q1093 := q781 + q1055
   have q1094 := HeckeWeil.Money.payScale 819199999959040000 340282366920938463463374607431768211456 (q1081 + q1093 + q1083) q1090 q742 q1092
   have q1095 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1932359571356060516641436063564277025076954018755666247679999999999999999999999999999999999999999999999999827820965113460939785698122428232224234568165935746165439907508 1) _
     (@HeckeWeil.Money.payLeft 819199999959040000 _ _ q783 q39 (@HeckeWeil.Money.payLeaf 40960000 819199999959040000 q39))
   have q1096 := HeckeWeil.Money.payLeft _ _ _ q1093 _ (HeckeWeil.Money.payLeft _ _ _ q1080 _ q1095)
   let q1098 := q785 + q1080
   have q1099 := HeckeWeil.Money.payRight _ _ _ q1098 _ (@HeckeWeil.Money.payRight 40960000 _ q1055 q781 q56 (@HeckeWeil.Money.payLeft 40960000 _ _ q778 q56 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q56
     (HeckeWeil.Money.payLeaf 40960000 40960000 q56))))
   have q1100 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705334840000 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q1100
   have q1102 := HeckeWeil.Money.payRight _ _ _ q785 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1101)
   let q1103 := q781 + (HeckeWeil.Money.scale 40960000 q56 + HeckeWeil.Money.scale 40960000 q57 + q778)
   have q1104 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payLeft _ _ _ q1103 _ q1102)
   let q1105 := q785 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705375800000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))) + q1103
   let q1106 := q1105 + q1083
   have q1107 := HeckeWeil.Money.payScale 40960000 1 (q1098 + q1103 + q1083) q1106 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1104
   have q1108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q72)
   have q1109 := HeckeWeil.Money.payLeft _ _ _ q796 _ (HeckeWeil.Money.payRight _ _ _ q931 _ q1108)
   have q1110 := HeckeWeil.Money.payRight _ _ _ q1105 _ (HeckeWeil.Money.payLeft _ _ _ q804 _ q1109)
   have q1112 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705375800000 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q1112
   have q1114 := HeckeWeil.Money.payRight _ _ _ q785 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1113)
   have q1115 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payLeft _ _ _ q1103 _ q1114)
   let q1116 := q785 + (q786 + (HeckeWeil.Money.scale 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705416760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1))) + q1103
   have q1117 := HeckeWeil.Money.payScale 40960000 1 q1106 (q1116 + q1083) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1115
   have q1118 := HeckeWeil.Money.payLeft _ _ _ q804 _ (@HeckeWeil.Money.payLeft 40960000 q936 _ q796 q733 (@HeckeWeil.Money.payLeft 40960000 q931 q788 q935 q733 (@HeckeWeil.Money.payLeaf 0 40960000 q733)))
   have q1119 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1117 (HeckeWeil.Money.payRight _ _ _ q1116 _ q1118)
   have q1121 := HeckeWeil.Money.payRight _ _ _ q1116 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q804 _ (@HeckeWeil.Money.payLeft 40960000 q790 _ q796 _ (@HeckeWeil.Money.payRight 40960000 _ q935 q788 _
     (HeckeWeil.Money.payLeft _ _ _ q789 _ q930))))
   let q1122 := q1116 + q805
   have q1123 := HeckeWeil.Money.payScale 10000 4096 q1122 (q1116 + (q788 + q935 + q796 + q804)) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q1121
   have q1124 := HeckeWeil.Money.payLeaf 2787593149676948235201148389446446949043499738539622399999999999999999999999999999999999999999999999999999751617087584334881398872075055153237499377042607827705416760000 64930000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 278759314967694823520114838944644694904349973853962240000 (Real.log 1)) _ q1124
   have q1126 := HeckeWeil.Money.payRight _ _ _ q785 _ (HeckeWeil.Money.payRight _ _ _ q786 _ q1125)
   have q1127 := HeckeWeil.Money.payLeft _ _ _ q805 _ (HeckeWeil.Money.payLeft _ _ _ q1103 _ q1126)
   have q1128 := HeckeWeil.Money.payScale 10000 6493 q1122 (q787 + q1103 + q805) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1127
   have q1134 := fun (q740 : q56 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q72) (q741 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q742 ≤ q39) (q743 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q121) (q744 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q745 : q107 ≤ q51) (q746 : q107 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q109) (q747 : q57 ≤ q748) (q749 : q748 = Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) + q116) (q750 : q116 = q113 + q48) (q751 : q46 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q51) (q752 : q733 = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + q753) (q754 : q755 ≤ q756)
     (q757 : q758 ≤ q759) (q760 : q48 ≤ q39) (q761 : HeckeWeil.Money.scale 100000000 q121 = HeckeWeil.Money.scale 1 q109) (q762 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q763 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q764 : Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q765 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q766 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q767 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q768 : Real.log 1 = 0) (q769 : q758 = q388) (q770 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q771 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q772 : q755 = HeckeWeil.Money.scale 200000000 q759) (q773 : q113 = HeckeWeil.Money.scale 5000 q46) (q774 : q753 = -q756) (q775 : q56 = -q57) => have q810 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q806) q809
     (HeckeWeil.Money.flipEq _ _ q775) :); have q818 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q814 (HeckeWeil.Money.payNeg _ _ _ _ q817) (HeckeWeil.Money.weakenEq _ _ q774) :); have q832 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q822 q831
     (@HeckeWeil.Money.weakenEq q113 _ q773) :); have q833 := (HeckeWeil.Money.stepLL _ _ _ q810 (HeckeWeil.Money.stepLL _ _ _ q818 q832) :); have q844 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q840 q843 (HeckeWeil.Money.flipEq _ _ q772) :);
     have q857 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q851 q856 (@HeckeWeil.Money.flipEq _ _ q771) :); have q861 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q847 _ q855) (HeckeWeil.Money.payRight _ _ _ q849 _ q860)
     (@HeckeWeil.Money.flipEq _ _ q770) :); have q872 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q869 (HeckeWeil.Money.payRight _ _ _ q868 _ q871) (HeckeWeil.Money.flipEq _ _ q769) :); have q873 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q844 q857) (HeckeWeil.Money.stepLL _ _ _ q861 q872) :); have q881 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 278759314967694823520114838944644694904349973649162240000 _) q880
     (HeckeWeil.Money.flipEq _ _ q768) :); have q900 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q879 _ q885) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q895 q899) (@HeckeWeil.Money.weakenEq _ _ q765) :);
     have q910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q899 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q905 q909) (@HeckeWeil.Money.weakenEq _ _ q764) :); have q927 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q921 q926
     (@HeckeWeil.Money.weakenEq _ _ q761) :); have q928 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q881 q900) (HeckeWeil.Money.stepLL _ _ _ q910 q927) :); have q940 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q916 _ q929) q939 (@HeckeWeil.Money.weakenEq q733 _ q752) :); have q949 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q945 q948 (@HeckeWeil.Money.weakenEq q46 _ q751) :);
     have q964 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q954 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q958 q963) (@HeckeWeil.Money.weakenEq q116 _ q750) :); have q978 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q968
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q973 q977) (@HeckeWeil.Money.weakenEq q748 _ q749) :); have q979 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q940 q949) (HeckeWeil.Money.stepLL _ _ _ q964 q978) :);
     have q980 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q833 q873) (HeckeWeil.Money.stepLL _ _ _ q928 q979) :); have q992 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q985 q987) q991
     (@HeckeWeil.Money.flipEq q107 _ q746) :); have q1005 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q998 q1004 q767 :); have q1018 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1012 q1017 q766 :); have q1019 := (HeckeWeil.Money.stepLT _ _ _ q992
     (HeckeWeil.Money.stepTT _ _ _ q1005 q1018) :); have q1030 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1023 q1029 q762 :); have q1034 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1031 (HeckeWeil.Money.payLeft _ _ _ q1021 _ q1033) q760 :);
     have q1043 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1040 q1042 q757 :); have q1050 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1046 (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1047) q754 :); have q1051 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1030 q1034) (HeckeWeil.Money.stepLL _ _ _ q1043 q1050) :); have q1057 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1052) q1056 q747 :);
     have q1060 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 278759314967694823520114838944644694904349973853962240000 _ _ _ q107
     (@HeckeWeil.Money.payLeft 278759314967694823520114838944644694904349973853962240000 _ q994 _ q107 q990)) (HeckeWeil.Money.payLeft _ _ _ q1059 _ q1058) q745 :); have q1073 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1065 q1072 q744 :);
     have q1078 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1070 _ q1075) (HeckeWeil.Money.payRight _ _ _ q1070 _ q1077) q743 :); have q1079 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1057 q1060) (HeckeWeil.Money.stepLL _ _ _ q1073 q1078) :); have q1097 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1094 (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1096) q741 :);
     have q1111 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1099) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1107 q1110) q740 :); have q1129 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1123 q1128 q763 :);
     have q1133 := (fun (q776 : q72 ≤ q734) => have q1120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1110 q1119 q776 :); have q1130 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1097 q1111)
     (HeckeWeil.Money.stepLL _ _ _ q1120 q1129) :); have q1131 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1019 q1051) (HeckeWeil.Money.stepLL _ _ _ q1079 q1130) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q980 q1131) :) :); (HeckeWeil.Money.refuteLe _ _ q1133 :)
   let q1141 := HeckeWeil.Money.scale 2 q67
   let q1142 := q722 + HeckeWeil.Money.scale 0 q65
   let q1143 := q720 + q1141
   let q1144 := q1142 + q1143
   let q1145 := HeckeWeil.Money.scale 6 q65
   have q1146 := HeckeWeil.Money.payScale 2 3 q1144 (q722 + q1145 + q1143) q65 (@HeckeWeil.Money.payLeft 6 _ _ _ q65 (@HeckeWeil.Money.payRight 6 _ _ q722 q65 (@HeckeWeil.Money.payLeaf 0 6 q65)))
   let q1147 := HeckeWeil.Money.scale 4 q66
   have q1148 := HeckeWeil.Money.payScale 2 1 q1144 (q1142 + (q1147 + q1141)) q66 (@HeckeWeil.Money.payRight 2 q1143 _ q1142 q66 (@HeckeWeil.Money.payLeft 2 q720 _ q1141 q66 (@HeckeWeil.Money.payLeaf 2 2 q66)))
   have q1150 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q1142 q1143 q55 (@HeckeWeil.Money.payLeft 2 _ q722 _ q55 (@HeckeWeil.Money.payLeaf 0 2 q55))) (@HeckeWeil.Money.payRight 2 q1143 _ q1142 q66
     (@HeckeWeil.Money.payLeft 2 q720 q1147 q1141 q66 (@HeckeWeil.Money.payLeaf 2 2 q66)))
   let q1152 := HeckeWeil.Money.scale 0 q55
   let q1153 := q720 + HeckeWeil.Money.scale 4 q67
   have q1154 := HeckeWeil.Money.payZero 6 (q1152 + HeckeWeil.Money.scale 0 q65 + q1153)
   have q1155 := HeckeWeil.Money.payRight _ _ _ q1152 _ (HeckeWeil.Money.payLeaf 0 6 q65)
   have q1157 := HeckeWeil.Money.payZero 1 (q1152 + q1145 + q1153)
   have q1158 := HeckeWeil.Money.payLeft _ _ _ q1145 _ (HeckeWeil.Money.payLeaf 0 1 q55)
   let q1160 := HeckeWeil.Money.scale 1 q55 + q1145
   have q1161 := HeckeWeil.Money.payScale 1 2 (q1160 + q1143) (q1160 + q1153) q67 (@HeckeWeil.Money.payRight 2 q1143 q1153 _ q67 (@HeckeWeil.Money.payRight 2 q1141 _ q720 q67 (@HeckeWeil.Money.payLeaf 2 2 q67)))
   have q1166 := fun (q1136 : HeckeWeil.Money.scale 1 q66 = HeckeWeil.Money.scale 3 q65) (q1137 : q67 = q67) (q1138 : 0 < q65) (q1139 : 0 < q55) => have q1149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1146 q1148
     (@HeckeWeil.Money.flipEq _ _ q1136) :); have q1151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1150 (@HeckeWeil.Money.payRight 2 q1143 _ _ q67 (@HeckeWeil.Money.payRight 2 q1141 _ q720 q67 (@HeckeWeil.Money.payLeaf 2 2 q67)))
     (HeckeWeil.Money.flipEq _ _ q1137) :); have q1156 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1154 (HeckeWeil.Money.payLeft _ _ _ q1153 _ q1155) q1138 :); have q1159 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1157
     (HeckeWeil.Money.payLeft _ _ _ q1153 _ q1158) q1139 :); have q1165 := (fun (q1140 : q1141 < q55) => have q1162 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1161 (@HeckeWeil.Money.payLeft 1 q1160 _ q1143 q55
     (@HeckeWeil.Money.payLeft 1 _ q722 q1145 q55 (@HeckeWeil.Money.payLeaf 1 1 q55))) q1140 :); have q1163 := (HeckeWeil.Money.stepTT _ _ _ q1156 (HeckeWeil.Money.stepTT _ _ _ q1159 q1162) :); have q1164 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1149 q1151) q1163 :); (HeckeWeil.Money.crash _ q1164 :) :); (HeckeWeil.Money.refuteLt _ _ q1165 :)
   let q1170 : ℝ := Nat.cast u.Y
   have q1173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1 q120) _ (HeckeWeil.Money.payLeaf 0 1 q1170)
   have q1174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
     (HeckeWeil.Money.payLeaf 1 1 q120)
   have q1175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q1170) _ q1174
   have q1181 := fun (q1169 : q1170 ≤ q120) (q1171 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q1170) =>
     have q1176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1173 q1175 q1169 :); have q1178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
     (@HeckeWeil.Money.payLeaf 1 1 _))) q1173 q1171 :); have q1180 := (fun (q1172 : q120 < Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
     have q1177 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1175 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q1172 :); have q1179 := (HeckeWeil.Money.stepLT _ _ _ q1176
     (HeckeWeil.Money.stepTL _ _ _ q1177 q1178) :); (HeckeWeil.Money.crash _ q1179 :) :); (HeckeWeil.Money.refuteLt _ _ q1180 :)
   have q1182 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
   have q1183 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
   have q1184 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q1185 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q1186 := HeckeWeil.Money.NormLemma.tr _ _ _ q1183 (HeckeWeil.Money.NormLemma.tr _ _ _ q1184 q1185)
   have q1187 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q1186
   have q1188 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1187) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
   have q1189 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1188
   have q1190 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q1191 := HeckeWeil.Money.NormLemma.tr _ _ _ q1182 (HeckeWeil.Money.NormLemma.tr _ _ _ q1189 q1190)
   have q1192 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q1191
   have q1193 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q105) q1192
   have q1194 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q1170) q1193
   have q1195 := HeckeWeil.Money.Translate.yes _ _ q1194 (y_small u)
   have q1196 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q1197 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1196
   have q1198 := HeckeWeil.Money.NormLemma.tr _ _ _ q1197 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q1199 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q1198
   have q1200 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q1199) (HeckeWeil.Money.NormLemma.rr q1170)
   have q1201 := HeckeWeil.Money.Translate.yes _ _ q1200 (y_big u)
   have q1202 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q120) (@Real.exp_pos _) (HeckeWeil.Money.protectCut _ q1181 q1195 q1201)
   have q1208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q1212 := fun (q1203 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1204 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1206 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q1203 :);
     have q1207 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q1204 :); have q1211 := (fun (q1205 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1209 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q1208 q1205 :);
     have q1210 := (HeckeWeil.Money.stepTT _ _ _ q1206 (HeckeWeil.Money.stepTT _ _ _ q1207 q1209) :); (HeckeWeil.Money.crash _ q1210 :) :); (HeckeWeil.Money.refuteLt _ _ q1211 :)
   have q1213 := HeckeWeil.Money.protectCut _ q1212 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1214 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q665 2) HeckeWeil.Money.DB.onePos q1213
   have q1215 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q34 _ q34 _ (HeckeWeil.Money.NormLemma.rr q34) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q115 (@HeckeWeil.Money.NormLemma.qp_nat 1) q650)) (@And.right _ _
     (@seedGrid_boundsV u))
   have q1218 := HeckeWeil.Money.DB.logPosLe _ _ q345 (HeckeWeil.Money.flipEq _ _ q350)
   have q1219 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q1220 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1227 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payRight 203823453 _ q706 q713 _ (@HeckeWeil.Money.payLeft 203823453 _ _ q52 _ (@HeckeWeil.Money.payLeaf 6139904234522973 203823453 _)))
   let q1228 := q63 + q710
   have q1229 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q1228 _ q1227)
   have q1230 := HeckeWeil.Money.payLeaf 105495 203823453 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q1231 := HeckeWeil.Money.scale 6139904234522973 (Real.log 1) + q52
   have q1232 := HeckeWeil.Money.payLeft _ _ _ q1231 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q1230)
   have q1233 := HeckeWeil.Money.payLeft _ _ _ q1228 _ (HeckeWeil.Money.payLeft _ _ _ q637 _ q1232)
   let q1234 := q50 + q1231 + q637
   let q1235 := q1234 + q1228
   have q1236 := HeckeWeil.Money.payScale 203823453 1 (q713 + q1231 + q637 + q1228 + q690) (q1235 + q690) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q690 _ q1233)
   have q1237 := HeckeWeil.Money.payLeaf 0 203823453 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q1237
   have q1239 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q1238)
   have q1240 := HeckeWeil.Money.payLeft _ _ _ q689 _ (HeckeWeil.Money.payRight _ _ _ q92 _ q1239)
   have q1241 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1236 (HeckeWeil.Money.payRight _ _ _ q1235 _ q1240)
   have q1247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q1251 := fun (q1242 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1243 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1245 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q1242 :);
     have q1246 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
     (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q1243 :); have q1250 := (fun (q1244 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q1248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q1247 q1244 :);
     have q1249 := (HeckeWeil.Money.stepTT _ _ _ q1245 (HeckeWeil.Money.stepTL _ _ _ q1246 q1248) :); (HeckeWeil.Money.crash _ q1249 :) :); (HeckeWeil.Money.refuteLe _ _ q1250 :)
   have q1252 := HeckeWeil.Money.protectCut _ q1251 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1253 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q665 1) HeckeWeil.Money.DB.onePos q1252
   have q1254 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1229 q1241 q1253
   have q1255 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payLeft 3069952000000000 _ q315 q78 q64 (@HeckeWeil.Money.payLeft 3069952000000000 _ q314 q70 q64 (@HeckeWeil.Money.payLeaf 6144 3069952000000000 q64)))
   have q1256 := HeckeWeil.Money.payLeft _ _ _ (q104 + q689) _ (HeckeWeil.Money.payRight _ _ _ q1234 _ q1255)
   have q1257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30711808 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 3069952000000000 q121)
   have q1258 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + (HeckeWeil.Money.scale 6144 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 30711808 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1257
   have q1259 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q1258)
   let q1260 := q63 + (HeckeWeil.Money.scale 6144 q64 + q70 + q78)
   have q1261 := HeckeWeil.Money.payRight _ _ _ (q1234 + q1260) _ q1259
   have q1268 := fun (q1262 : q1170 ≤ q120) (q1263 : q32 ≤ q1170) => have q1267 := (fun (q1264 : q120 < q32) => have q1265 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q120 q32 (@HeckeWeil.Money.payRight 1 _ _ _ q120
     (@HeckeWeil.Money.payRight 1 _ _ _ q120 (HeckeWeil.Money.payLeaf 1 1 q120))) (@HeckeWeil.Money.payLeft 1 _ _ _ q32 (@HeckeWeil.Money.payLeaf 1 1 q32)) q1264) (@HeckeWeil.Money.payLe 1 _ _ _ q32 q1170
     (@HeckeWeil.Money.payLeft 1 _ _ _ q32 (@HeckeWeil.Money.payLeaf 1 1 q32)) (@HeckeWeil.Money.payRight 1 _ _ _ q1170 (@HeckeWeil.Money.payLeft 1 _ _ _ q1170 (HeckeWeil.Money.payLeaf 0 1 q1170))) q1263) :);
     have q1266 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q1170 q120 (@HeckeWeil.Money.payRight 1 _ _ _ q1170 (@HeckeWeil.Money.payLeft 1 _ _ _ q1170 (HeckeWeil.Money.payLeaf 0 1 q1170)))
     (@HeckeWeil.Money.payRight 1 _ _ _ q120 (@HeckeWeil.Money.payRight 1 _ _ _ q120 (HeckeWeil.Money.payLeaf 1 1 q120))) q1262) q1265 :); (HeckeWeil.Money.crash _ q1266 :) :); (HeckeWeil.Money.refuteLt _ _ q1267 :)
   have q1269 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q32) (HeckeWeil.Money.NormLemma.rr q1170)
   have q1270 := HeckeWeil.Money.Translate.yes _ _ q1269 (And.right (dim_bounds u))
   have q1271 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q32) _ _ _ (HeckeWeil.Money.Bridge.right q120) q309 (HeckeWeil.Money.protectCut _ q1268 q1195 q1270)
   have q1272 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1256 q1261 q1271
   have q1273 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payRight 3069951999993856 _ q1231 q50 _ (@HeckeWeil.Money.payLeft 3069951999993856 _ _ q52 _ (@HeckeWeil.Money.payLeaf 3069952234529117 3069951999993856 _)))
   have q1274 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q1260 _ q1273)
   have q1275 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payLeft 3069951999993856 _ q71 q78 q64 (@HeckeWeil.Money.payLeft 3069951999993856 _ _ q70 q64 (@HeckeWeil.Money.payLeaf 6144 3069951999993856 q64)))
   have q1276 := HeckeWeil.Money.payRight _ _ _ (q53 + q637) _ q1275
   have q1277 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q308
   have q1278 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1274 (HeckeWeil.Money.payLeft _ _ _ q125 _ q1276) q1277
   have q1279 := HeckeWeil.Money.stepTL _ _ _ q1254 (HeckeWeil.Money.stepLL _ _ _ q1272 q1278)
   have q1282 := fun (q30 : ¬q37 ≤ seedErrV u) => have q469 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q468 q30) :); have q470 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q41 _
     (@HeckeWeil.Money.DB.invSame q41) (@HeckeWeil.Money.DB.rpNN q40 _ q412)) q469 :); have q471 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q470) :); have q484 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q483 q470) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q438 q478 (HeckeWeil.Money.weakenEq _ _ q484) :); have q486 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q439 q471) q485 :); have q500 := (HeckeWeil.Money.protectCut _ q499 (HeckeWeil.Money.protectCut _ q483 q470) (Real.sqrt_nonneg q81) :); have q501 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q500) :); have q502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q477 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q488 q493) q501 :); have q519 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q39)
     (HeckeWeil.Money.protectCut _ q517 q500 q518) :); have q520 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q519) :); have q521 := (HeckeWeil.Money.stepLL _ _ _ q502 (HeckeWeil.Money.payLe _ _ _ _ _ _ q509 q511 q520) :);
     have q533 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q519) q306 :); have q534 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q533) :); have q535 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q527 q530) (HeckeWeil.Money.payRight _ _ _ q526 _ q532) q534 :); have q595 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q519 :); have q600 := (HeckeWeil.Money.protectCut _ q578
     (HeckeWeil.Money.DB.rpLog _ _ _ q579 q580) q594 (HeckeWeil.Money.DB.logPosLe _ _ q306 q340) q595 q599 :); have q601 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q600) :); have q615 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q543 q546 q601) (HeckeWeil.Money.payLe _ _ _ _ _ _ q609 q613 q614) :); have q616 := (HeckeWeil.Money.stepLL _ _ _ q521 (HeckeWeil.Money.stepLL _ _ _ q535 q615) :);
     have q617 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q428 q486) q616 :); have q641 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q631 _ q634) q640 (@HeckeWeil.Money.DB.logPosLt _ q100
     (@HeckeWeil.Money.DB.Same.pos q41 _ (@HeckeWeil.Money.DB.invSame q41) (@HeckeWeil.Money.DB.rpPos q40 _ q519)) q469) :); have q642 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q632 q633) q641 :);
     have q653 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q639 _ q645) (@HeckeWeil.Money.payLeft 6144 q639 _ _ q57 (@HeckeWeil.Money.payRight 6144 q607 _ q638 q57 (@HeckeWeil.Money.payLeft 6144 q145 _ q370 q57
     (HeckeWeil.Money.payLeft _ _ _ q62 _ q139)))) (HeckeWeil.Money.DB.logPosLe _ _ q533 q652) :); have q682 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q665 _ _ _ (HeckeWeil.Money.Bridge.right 1)
     (HeckeWeil.Money.protectCut _ q671 q600 q289) q681 :); have q683 := (HeckeWeil.Money.stepLT _ _ _ q653 (HeckeWeil.Money.payLt _ _ _ _ _ _ q661 q664 q682) :); have q705 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q106) _ _ _ (HeckeWeil.Money.Bridge.right q39) q600 q704 :); have q1135 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q34) (HeckeWeil.Money.stepTL _ _ _ q533 q652) :);
     have q1167 := (HeckeWeil.Money.protectCut _ q1166 (HeckeWeil.Money.DB.mulScale 2 0 q65) (HeckeWeil.Money.NormLemma.rr q67) q352 q1135 :); have q1168 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q55) _ q1141 _
     (@HeckeWeil.Money.Bridge.dyadic _ q67 q72 (HeckeWeil.Money.Bridge.right q67) 1) q1135 q1167 :); have q1216 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q533 q652) q1215 :);
     have q1217 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q115 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q115) q533) :); have q1221 := (HeckeWeil.Money.protectCut _ q1134 q1168 (@HeckeWeil.Money.Bridge.tangent _ q39 q51
     (HeckeWeil.Money.Bridge.right q39) 128 (HeckeWeil.Money.protectCut _ q517 q500 q518)) q1202 q1214 q705 (HeckeWeil.Money.DB.mulLogP _ _ q600) q1216 q1217 (HeckeWeil.Money.DB.mulLogP _ _ q533) (HeckeWeil.Money.DB.mulLogP _ _ q519)
     (HeckeWeil.Money.DB.mulLogP _ _ q353) q1218 (HeckeWeil.Money.DB.logPosLe _ _ q341 q344) (HeckeWeil.Money.DB.logPosLe _ _ q306 q340) (HeckeWeil.Money.DB.rpQ _ 0 99999999 q289) q1219 q614 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
     (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (HeckeWeil.Money.DB.powLog q38 100) (@Real.log_exp _) q1220 (HeckeWeil.Money.DB.powLog (P u) 200000000)
     (HeckeWeil.Money.DB.powLog q40 5000) (Real.log_inv q36) (Real.log_inv q34) :); have q1222 := (HeckeWeil.Money.protectCut _ q739 q1221 (HeckeWeil.Money.DB.addNP _ _ q320 q353) :); have q1223 := (HeckeWeil.Money.protectCut _ q731
     (HeckeWeil.Money.NormLemma.rr q67) q1222 :); have q1224 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q67) _ q722 _ q717 (HeckeWeil.Money.DB.addNP _ _ q320 q353) q1223 :);
     have q1225 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q690 _ q708) q716 q1224 :); have q1226 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q686 q691 q705) q1225 :);
     have q1280 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q642 q683) (HeckeWeil.Money.stepTT _ _ _ q1226 q1279) :); have q1281 := (HeckeWeil.Money.stepLT _ _ _ q369 (HeckeWeil.Money.stepLT _ _ _ q617 q1280) :);
     (HeckeWeil.Money.crash _ q1281 :)
   have q1283 := LE.le.trans q29 (Classical.byContradiction q1282)
   have q1287 := fun (q1284 : ActDataV.View D) => have q1285 := (@shiftCenter_orbitV u _ q4 q5 q6 M l (roundedV q6 q20 (ActDataV.lens D q1284) ∘ f) :);
     (@OrbitV.mono _ _ _ _ (@dvd_refl ℕ Nat.instMonoid (ParamV.D u)) (twitchV D l f q1284) q1285 q20 :)
   have q1288 := Script.numberField (ActDataV.script D)
   have q1289 := @Tape.Valid.toRegister _ _ _ qi2
   have q1290 := @ActDataV.instIsTotallyComplexKScript u D
   have q1291 := @instFThOfFlagTheory (Cut t.Reg) qi1
   have q1292 := @add_le_add _ _ _ q9 (@covariant_swap_add_of_covariant_add _ _ _ q9) (dist q7 (Blocks.mix (Tiles.blocks (prism c)) fun v => pixelV m (twitchV D l f v) v)) _ _ _ q1283 (@dist_focusV qi1 _ _ _ _ qi2 _ hm s c _ q1287)
   exact Eq.mpr (_root_.id q8) (LE.le.trans (@dist_triangle _ _ q7 _ _) q1292))

lemma cadd_focusV (x : D.View → TapeBits → u.Grid u.D) (z : TapeBits → α) :
    cadd (c.focusV m x) (m.f u.base z) =
      c.prism.blocks.mix (fun v =>
        cadd (m.f u.base (binV (seedGrid_dvdV u) (D.lens v) (x v))) (m.f u.base z)) := by
  have h := c.prism_splitsV hm
  rw [Blocks.mix_cadd, (h.fits_f u.base z).mix_const]
  · rfl
  · exact fun _ => h.fits_f u.base _
  · exact fun _ => h.fits_f u.base _

variable (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ)

include hq

lemma cadd_twitchV :
    cadd (c.focusV m (fun _ => centerV D.arena l)) (m.f u.base (q ∘ l.mark)) =
      cadd (c.focusV m (twitchV D l (a ∘ q))) (m.f u.base (q ∘ l.mark)) := by
  rw [c.cadd_focusV hm, c.cadd_focusV hm]
  refine congrArg _ (funext fun v => ?_)
  let shift := roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ (a ∘ q)
  have hx := balanced_bin_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq
  have hy := balanced_shift_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq shift
  exact (m.f_prod u.base hx).symm.trans ((m.f_congr u.base hx hy
    (rounded_joint_iffV D.arena l (seedGrid_dvdV u) _ q a)).trans (m.f_prod u.base hy))

set_option maxHeartbeats 4000000 in
lemma absorbV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    let H := cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u := by
  let Z := m.f u.base (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e : m.act g Z = Z :=
    (m.act_f_eq u.base hq g).trans (congrArg (m.f u.base) (funext fun _ => by simp [g]))
  have d (x y) : dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focusV hm
    ((center_orbitV D.arena l).mono (seedGrid_dvdV u)))
  have d₂ := c.dist_twitchV hm l (a ∘ q)
  have d₃ : dist (m.act g Y) (m.act g (c.photoV m l)) ≤ 4 * seedErrV u := by
    rw [Meter.act,dist_gateAct,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z) = cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
  let F := c.focusV m (fun _ => centerV D.arena l)
  have left : dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4 * seedErrV u + (seedErrV u + seedErrV u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitchV hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right : dist (cadd F Z) (cadd Y Z) ≤ seedErrV u + 4 * seedErrV u :=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                     let qq3 := 4 * seedErrV u + (seedErrV u + seedErrV u) + (seedErrV u + 4 * seedErrV u)
                                                                     let qq4 := Real.log (Nat.cast (Param.r u.base))
                                                                     let qq5 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                                     let qq6 := qq5 ^ HeckeWeil.Money.NormLemma.qp 0 9
                                                                     let qq7 := Real.log qq6
                                                                     have qq8 := HeckeWeil.Money.payLeaf 1228800000 1228800000 qq7
                                                                     let qq9 := qq6⁻¹
                                                                     let qq10 := Real.log qq9
                                                                     let qq11 := HeckeWeil.Money.scale 1228800000 qq10
                                                                     have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq8)
                                                                     let qq13 := Real.log qq4
                                                                     let qq14 := HeckeWeil.Money.scale 286720000 qq13
                                                                     let qq15 := Real.log qq5
                                                                     let qq16 := HeckeWeil.Money.scale 409600000 qq15
                                                                     let qq17 := qq14 + qq16
                                                                     have qq18 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq17 _ qq12)
                                                                     let qq19 := qq5 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                                     let qq20 := Real.log qq19
                                                                     let qq21 := HeckeWeil.Money.scale 1228800000 qq20
                                                                     let qq22 := qq19⁻¹
                                                                     let qq23 := Real.log qq22
                                                                     let qq24 := qq21 + HeckeWeil.Money.scale 1228800000 qq23
                                                                     let qq25 := HeckeWeil.Money.NormLemma.qp 3 0 * qq22
                                                                     let qq26 := Real.log qq25
                                                                     let qq27 := HeckeWeil.Money.scale 1228800000 qq26
                                                                     let qq28 := qq27 + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                     let qq29 := qq24 + qq28
                                                                     let qq30 : ℝ := Nat.cast u.base.t
                                                                     let qq31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq30
                                                                     let qq32 := Real.log qq31
                                                                     let qq33 := HeckeWeil.Money.scale 286720000 qq32
                                                                     let qq34 := HeckeWeil.Money.scale 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq33
                                                                     let qq35 := Real.log qq30
                                                                     let qq36 := HeckeWeil.Money.scale 286720000 qq35
                                                                     let qq37 := qq36 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                                     let qq38 := qq34 + qq37
                                                                     let qq39 := qq29 + qq38
                                                                     have qq40 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq18)
                                                                     have qq41 := HeckeWeil.Money.payLeaf 1228800000 1228800000 qq10
                                                                     let qq42 := HeckeWeil.Money.scale 2457600000 qq7
                                                                     have qq43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq41)
                                                                     have qq44 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq17 _ qq43)
                                                                     have qq45 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq40 (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq44) (@HeckeWeil.Money.flipEq qq10 _ (@Real.log_inv qq6))
                                                                     have qq46 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (@HeckeWeil.Money.payLeft 1228800000 _ qq24 qq28 qq23 (@HeckeWeil.Money.payRight 1228800000 _ _ qq21 qq23
                                                                       (@HeckeWeil.Money.payLeaf 0 1228800000 qq23)))
                                                                     let qq47 := HeckeWeil.Money.scale 2457600000 qq10
                                                                     let qq48 := qq42 + qq47
                                                                     let qq49 := qq17 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq48)
                                                                     let qq50 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq49
                                                                     let qq51 := HeckeWeil.Money.scale 0 qq23
                                                                     have qq52 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (HeckeWeil.Money.payLeaf 0 1228800000 qq20)
                                                                     have qq53 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq52)
                                                                     have qq54 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq53)
                                                                     have qq55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq46) qq54 (@HeckeWeil.Money.weakenEq qq23 _ (@Real.log_inv qq19))
                                                                     have qq56 := HeckeWeil.Money.payLeaf 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 2867200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                                     have qq57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq56
                                                                     have qq58 := HeckeWeil.Money.payLeft _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq57
                                                                     let qq59 := HeckeWeil.Money.scale 0 qq20 + qq51
                                                                     let qq60 := qq59 + qq28
                                                                     let qq61 := qq60 + qq38
                                                                     have qq62 := HeckeWeil.Money.payLeft _ _ _ qq61 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq58)
                                                                     let qq63 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq49
                                                                     let qq64 := qq63 + qq61
                                                                     have qq65 := HeckeWeil.Money.payScale 286720000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq64
                                                                       (qq50 + qq61) 1 qq62
                                                                     have qq66 := HeckeWeil.Money.payLeaf 286720000 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                                     have qq67 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1) _ qq66
                                                                     have qq68 := HeckeWeil.Money.payLeft _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq67
                                                                     have qq69 := HeckeWeil.Money.payLeft _ _ _ qq61 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq68)
                                                                     have qq70 := HeckeWeil.Money.payScale 286720000 1 qq64
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 573440000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq49 + qq61)
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq69
                                                                     have qq71 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq65 qq70 (@HeckeWeil.Money.flipEq _ _
                                                                       (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                                     have qq72 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                                     have qq73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq72
                                                                     have qq74 := HeckeWeil.Money.payRight _ _ _ qq34 _ (HeckeWeil.Money.payRight _ _ _ qq36 _ qq73)
                                                                     have qq75 := HeckeWeil.Money.payRight _ _ _ qq63 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq74)
                                                                     have qq76 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq69 qq75 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                                     have qq77 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq45 qq55) (HeckeWeil.Money.stepLL _ _ _ qq71 qq76)
                                                                     have qq78 := HeckeWeil.Money.payLeaf 286720000 655360000 (Real.log 1)
                                                                     have qq79 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq78
                                                                     have qq80 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq79
                                                                     let qq81 := qq34 + (qq36 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                                     have qq82 := HeckeWeil.Money.payLeft _ _ _ (qq60 + qq81) _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq80)
                                                                     have qq83 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq82 (@HeckeWeil.Money.payZero 655360000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                                     have qq84 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (@HeckeWeil.Money.payRight 942080000 _ qq28 qq59 _ (@HeckeWeil.Money.payRight 942080000 _ _ qq27 _
                                                                       (@HeckeWeil.Money.payLeaf 286720000 942080000 _)))
                                                                     let qq85 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 286720000 (Real.log 1)) + qq49
                                                                     have qq86 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000 1884160000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log 1)) _ qq86
                                                                     have qq88 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq87
                                                                     let qq89 := qq59 + (qq27 + HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) + qq81
                                                                     have qq90 := HeckeWeil.Money.payLeft _ _ _ qq89 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq88)
                                                                     have qq91 := HeckeWeil.Money.payScale 942080000 2 (qq85 + qq89)
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 286720000 (Real.log 1)) + qq49 + qq89) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq90
                                                                     have qq92 := HeckeWeil.Money.payLeaf 286720000 942080000 (Real.log 1)
                                                                     have qq93 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq92
                                                                     have qq94 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq93
                                                                     have qq95 := HeckeWeil.Money.payLeft _ _ _ qq89 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq94)
                                                                     have qq96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq85 _ qq84) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq91 qq95) (@HeckeWeil.Money.weakenEq _ _
                                                                       (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                                     have qq97 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                                     have qq98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq97
                                                                     have qq99 := HeckeWeil.Money.payRight _ _ _ qq34 _ (HeckeWeil.Money.payRight _ _ _ qq36 _ qq98)
                                                                     let qq100 := qq27 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                     let qq101 := qq59 + qq100
                                                                     let qq102 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq49
                                                                     have qq103 := HeckeWeil.Money.payRight _ _ _ qq102 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq99)
                                                                     let qq104 := qq101 + (qq34 + (qq36 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                                     have qq105 := HeckeWeil.Money.payScale 286720000 1 (qq102 + qq104) (qq102 + (qq101 + qq81)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq103
                                                                     have qq106 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (@HeckeWeil.Money.payRight 286720000 qq100 _ qq59 _ (@HeckeWeil.Money.payRight 286720000 _ _ qq27 _
                                                                       (@HeckeWeil.Money.payLeaf 0 286720000 _)))
                                                                     have qq107 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq105 (HeckeWeil.Money.payRight _ _ _ qq102 _ qq106)
                                                                     have qq108 := HeckeWeil.Money.payLeaf 286720000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                                     have qq109 := HeckeWeil.Money.payRight _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq108)
                                                                     have qq110 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq109
                                                                     have qq111 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq107 (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq110) (@HeckeWeil.Money.flipEq _ _
                                                                       (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                                     have qq112 := HeckeWeil.Money.payLeaf 0 286720000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                                     let qq113 := HeckeWeil.Money.scale 0 qq35
                                                                     let qq114 := qq113 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                                     have qq115 := HeckeWeil.Money.payLeft _ _ _ qq114 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq112)
                                                                     let qq116 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq17 + (HeckeWeil.Money.scale 573440000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 99 0)) + qq48))
                                                                     have qq117 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq115)
                                                                     have qq118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 286720000 qq35)
                                                                     have qq119 := HeckeWeil.Money.payRight _ _ _ qq101 _ (HeckeWeil.Money.payRight _ _ _ qq34 _ qq118)
                                                                     have qq120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq117 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq119)
                                                                     have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                                       (HeckeWeil.Money.payLeaf 286720000 286720000 qq32)
                                                                     have qq122 := HeckeWeil.Money.payRight _ _ _ qq101 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq121)
                                                                     have qq131 := fun (qq123 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq124 : HeckeWeil.Money.scale 10000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq126 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                       (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
                                                                       (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq123 :);
                                                                       have qq127 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq124 :); have qq130 := (fun (qq125 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                                       have qq128 := (HeckeWeil.Money.stepTL _ _ _ qq127 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq125) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq126 qq128) :) :);
                                                                       (HeckeWeil.Money.refuteLe _ _ qq130 :)
                                                                     have qq132 := HeckeWeil.Money.protectCut _ qq131 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                     have qq133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                     have qq134 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                       (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                                     have qq135 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq134
                                                                     have qq136 := HeckeWeil.Money.NormLemma.tr _ _ _ qq135 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                                     have qq137 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq136
                                                                     have qq138 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq137) (HeckeWeil.Money.NormLemma.rr qq30)
                                                                     have qq139 := HeckeWeil.Money.Translate.yes _ _ qq138 (Param.t_big u.base)
                                                                     have qq140 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq139
                                                                     have qq141 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq132 qq140)
                                                                     have qq142 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq120 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq122) (HeckeWeil.Money.flipEq _ _ qq141)
                                                                     have qq143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                       (@HeckeWeil.Money.payLeft 1228800000 _ qq42 qq47 qq7 qq8)
                                                                     have qq144 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq17 _ qq143)
                                                                     let qq145 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 573440000 qq32
                                                                     let qq146 := qq145 + qq114
                                                                     let qq147 := qq101 + qq146
                                                                     let qq148 := HeckeWeil.Money.scale 1228800000 qq7
                                                                     let qq149 := qq148 + qq47
                                                                     let qq150 := HeckeWeil.Money.scale 573440000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq149
                                                                     let qq151 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq17 + qq150) + qq147
                                                                     have qq152 := HeckeWeil.Money.payScale 122880000 10 qq151 (qq116 + qq147) qq7 (HeckeWeil.Money.payLeft _ _ _ qq147 _ qq144)
                                                                     have qq153 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 122880000 qq17 _ qq150 qq15
                                                                       (@HeckeWeil.Money.payRight 122880000 qq16 _ qq14 qq15 (@HeckeWeil.Money.payLeaf 409600000 122880000 qq15)))
                                                                     let qq154 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq14 + HeckeWeil.Money.scale 532480000 qq15 + qq150) + qq147
                                                                     have qq155 := HeckeWeil.Money.payScale 122880000 1 qq151 qq154 qq15 (HeckeWeil.Money.payLeft _ _ _ qq147 _ qq153)
                                                                     let qq158 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq30)
                                                                     let qq161 := HeckeWeil.Money.scale 1 qq5
                                                                     let qq162 := HeckeWeil.Money.scale 100 qq4
                                                                     let qq164 := HeckeWeil.Money.scale 100 qq158
                                                                     let qq165 := HeckeWeil.Money.scale 100 qq31 + qq164
                                                                     let qq166 := HeckeWeil.Money.scale 0 qq4 + qq161 + qq165
                                                                     let qq167 := qq162 + qq161
                                                                     have qq168 := HeckeWeil.Money.payScale 1 100 qq166 (qq167 + qq165) qq4 (@HeckeWeil.Money.payLeft 100 _ _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ qq162 qq161 qq4
                                                                       (@HeckeWeil.Money.payLeaf 0 100 qq4)))
                                                                     let qq169 := HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 qq5
                                                                     have qq170 := HeckeWeil.Money.payScale 1 1 qq166 (qq169 + qq165) qq5 (@HeckeWeil.Money.payLeft 1 _ _ qq165 qq5 (@HeckeWeil.Money.payRight 1 qq161 _ _ qq5
                                                                       (@HeckeWeil.Money.payLeaf 1 1 qq5)))
                                                                     have qq172 := HeckeWeil.Money.payLeft _ _ _ qq164 _ (HeckeWeil.Money.payLeaf 0 100 qq31)
                                                                     let qq173 := HeckeWeil.Money.scale 0 qq31
                                                                     have qq174 := HeckeWeil.Money.payRight _ _ _ qq173 _ (HeckeWeil.Money.payLeaf 100 100 qq158)
                                                                     let qq177 := qq173 + qq164
                                                                     have qq178 := HeckeWeil.Money.payLeft _ _ _ qq177 _ (@HeckeWeil.Money.payRight 1 qq161 _ qq162 qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5))
                                                                     have qq183 := fun (qq156 : 0 < qq31) (qq157 : qq158 ≤ qq4) (qq159 : qq158 = qq31) (qq160 : qq161 = qq162) => have qq171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq168 qq170
                                                                       (HeckeWeil.Money.flipEq _ _ qq160) :); have qq175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq169 _ qq172)
                                                                       (HeckeWeil.Money.payRight _ _ _ qq169 _ qq174) (HeckeWeil.Money.flipEq _ _ qq159) :); have qq176 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                       (HeckeWeil.Money.payRight _ _ _ qq169 _ qq174) (@HeckeWeil.Money.payLeft 100 qq169 _ _ qq4 (@HeckeWeil.Money.payLeft 100 _ qq162 _ qq4
                                                                       (@HeckeWeil.Money.payLeaf 0 100 qq4))) qq157 :); have qq182 := (fun (qq163 : qq5 < 0) => have qq179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq178
                                                                       (HeckeWeil.Money.payZero 1 (qq167 + qq177)) qq163 :); have qq180 := (HeckeWeil.Money.stepTT _ _ _ qq179 (@HeckeWeil.Money.payLt 99 _ _ _ _ qq31
                                                                       (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 qq177 qq165 qq167 qq31 qq172) qq156) :); have qq181 := (HeckeWeil.Money.stepLT _ _ _
                                                                       (HeckeWeil.Money.stepLL _ _ _ qq171 qq175) (HeckeWeil.Money.stepLT _ _ _ qq176 qq180) :); (HeckeWeil.Money.crash _ qq181 :) :); (HeckeWeil.Money.refuteLt _ _ qq182 :)
                                                                     have qq184 := HeckeWeil.Money.DB.rpPos _ qq30 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                     have qq185 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                     have qq186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq30 qq30 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq30)))
                                                                     have qq187 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq185 qq186
                                                                     have qq188 := HeckeWeil.Money.Translate.yes _ _ qq187 (Param.r_eq u.base)
                                                                     have qq189 := HeckeWeil.Money.DB.logPosLe _ _ qq184 (HeckeWeil.Money.flipEq _ _ qq188)
                                                                     have qq190 := HeckeWeil.Money.NormLemma.ticomm qq30 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq191 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                     have qq192 := HeckeWeil.Money.protectCut _ qq183 (HeckeWeil.Money.DB.mulPP _ _ qq132 qq140) qq189 (HeckeWeil.Money.DB.rpLog _ _ _ qq190 qq191)
                                                                       (HeckeWeil.Money.DB.mulScale 99 0 qq4)
                                                                     have qq193 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 9 qq192)
                                                                     have qq194 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq152 qq155 qq193
                                                                     have qq195 := HeckeWeil.Money.stepLL _ _ _ qq111 (HeckeWeil.Money.stepLL _ _ _ qq142 qq194)
                                                                     have qq196 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq83 qq96) qq195
                                                                     have qq197 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 409600000 _ _ qq150 qq15
                                                                       (@HeckeWeil.Money.payRight 409600000 _ _ qq14 qq15 (@HeckeWeil.Money.payLeaf 122880000 409600000 qq15)))
                                                                     let qq198 := HeckeWeil.Money.scale 122880000 qq15
                                                                     let qq199 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + (qq14 + qq198 + qq150)
                                                                     let qq200 := qq199 + qq147
                                                                     have qq201 := HeckeWeil.Money.payScale 409600000 1 qq200 qq154 qq15 (HeckeWeil.Money.payLeft _ _ _ qq147 _ qq197)
                                                                     let qq202 := qq21 + qq51
                                                                     let qq203 := qq202 + qq100 + qq146
                                                                     have qq204 := HeckeWeil.Money.payScale 409600000 3 qq200 (qq199 + qq203) qq20 (@HeckeWeil.Money.payRight 1228800000 qq147 _ qq199 qq20
                                                                       (@HeckeWeil.Money.payLeft 1228800000 qq101 _ qq146 qq20 (@HeckeWeil.Money.payLeft 1228800000 qq59 _ qq100 qq20 qq52)))
                                                                     have qq205 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq201 qq204 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ qq5 0 2 qq192))
                                                                     let qq206 := HeckeWeil.Money.scale 0 qq13
                                                                     have qq207 := HeckeWeil.Money.payRight _ _ _ (qq206 + qq198) _ (HeckeWeil.Money.payLeft _ _ _ qq149 _ qq108)
                                                                     have qq208 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq207
                                                                     have qq209 := HeckeWeil.Money.payLeft _ _ _ qq198 _ (HeckeWeil.Money.payLeaf 0 286720000 qq13)
                                                                     have qq210 := HeckeWeil.Money.payLeft 286720000 (qq206 + qq198) (qq14 + qq198) qq150 qq13 qq209
                                                                     have qq211 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq210
                                                                     have qq212 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq203 _ qq208) (HeckeWeil.Money.payLeft _ _ _ qq203 _ qq211)
                                                                     have qq213 := HeckeWeil.Money.payRight _ _ _ qq206 _ (HeckeWeil.Money.payLeaf 122880000 286720000 qq15)
                                                                     let qq214 := HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq149
                                                                     have qq215 := HeckeWeil.Money.payLeft 286720000 (qq206 + qq198) (qq206 + qq16) qq214 qq15 qq213
                                                                     have qq216 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ qq215
                                                                     have qq227 := fun (qq217 : qq161 = qq162) (qq218 : qq158 = qq31) (qq219 : qq158 ≤ qq4) (qq220 : 0 < qq31) => have qq222 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                       (HeckeWeil.Money.payRight _ _ _ qq169 _ qq174) (@HeckeWeil.Money.payLeft 100 qq169 _ qq177 qq4 (@HeckeWeil.Money.payLeft 100 _ qq162 _ qq4
                                                                       (@HeckeWeil.Money.payLeaf 0 100 qq4))) qq219 :); have qq226 := (fun (qq221 : qq5 ≤ 0) => have qq223 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                                       (@HeckeWeil.Money.payLeft 1 qq167 _ qq165 qq5 (@HeckeWeil.Money.payRight 1 qq161 _ qq162 qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)))
                                                                       (@HeckeWeil.Money.payZero 1 _) qq221 :); have qq224 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq31 (@HeckeWeil.Money.payZero 100 _)
                                                                       (@HeckeWeil.Money.payRight 100 qq177 qq165 _ qq31 qq172) qq220) qq223 :); have qq225 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                                                                       (@HeckeWeil.Money.payLe 1 _ qq166 _ qq162 qq161 qq168 qq170 (@HeckeWeil.Money.flipEq qq161 qq162 qq217)) (@HeckeWeil.Money.payLe 100 _ _ _ qq31 qq158
                                                                       (HeckeWeil.Money.payRight _ _ _ qq169 _ qq172) (HeckeWeil.Money.payRight _ _ _ qq169 _ qq174) (@HeckeWeil.Money.flipEq qq158 qq31 qq218)))
                                                                       (HeckeWeil.Money.stepLT _ _ _ qq222 qq224) :); (HeckeWeil.Money.crash _ qq225 :) :); (HeckeWeil.Money.refuteLe _ _ qq226 :)
                                                                     have qq228 := HeckeWeil.Money.protectCut _ qq227 (HeckeWeil.Money.DB.mulScale 99 0 qq4) (HeckeWeil.Money.DB.rpLog _ _ _ qq190 qq191) qq189
                                                                       (HeckeWeil.Money.DB.mulPP _ _ qq132 qq140)
                                                                     have qq229 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq228)
                                                                     have qq230 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq212 (HeckeWeil.Money.payLeft _ _ _ qq203 _ qq216) qq229
                                                                     have qq231 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 1228800000 qq26)
                                                                     have qq232 := HeckeWeil.Money.payLeft _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq231)
                                                                     let qq233 := qq206 + qq16 + qq214
                                                                     let qq234 := HeckeWeil.Money.scale 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233
                                                                     have qq235 := HeckeWeil.Money.payLeaf 0 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                     let qq236 := HeckeWeil.Money.scale 0 qq26
                                                                     have qq237 := HeckeWeil.Money.payRight _ _ _ qq202 _ (HeckeWeil.Money.payRight _ _ _ qq236 _ qq235)
                                                                     have qq238 := HeckeWeil.Money.payRight _ _ _ qq234 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq237)
                                                                     let qq239 := qq236 + HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                                     have qq240 := HeckeWeil.Money.payLeft _ _ _ qq239 _ (@HeckeWeil.Money.payRight 1228800000 qq51 _ qq21 qq23 (@HeckeWeil.Money.payLeaf 0 1228800000 qq23))
                                                                     have qq241 := HeckeWeil.Money.payRight _ _ _ qq234 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq240)
                                                                     have qq242 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) qq228
                                                                     have qq243 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq19) qq242
                                                                     have qq244 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 qq22) qq243
                                                                     have qq245 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq244)
                                                                     have qq246 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq234 _ qq232) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq238 qq241) qq245
                                                                     have qq247 := HeckeWeil.Money.payLeaf 0 19872563199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1
                                                                     have qq248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq247
                                                                     have qq249 := HeckeWeil.Money.payLeft _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq248
                                                                     let qq250 := qq24 + qq239
                                                                     let qq251 := qq250 + qq146
                                                                     have qq252 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq249)
                                                                     let qq253 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233 + qq251
                                                                     have qq254 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997515758364 6931 qq253
                                                                       (qq234 + qq251) 1 qq252
                                                                     have qq255 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975164383000000 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975157583640000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq255
                                                                     have qq257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq256
                                                                     have qq258 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq257)
                                                                     let qq259 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 57343999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950321966640000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233 + qq251
                                                                     have qq260 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997515758364 10000 qq253 qq259
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq258
                                                                     have qq261 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq254 qq260 HeckeWeil.Money.LogConst.lower
                                                                     have qq262 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161167370000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq263 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq262
                                                                     have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq263
                                                                     have qq265 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq264)
                                                                     let qq266 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233 + qq251
                                                                     have qq267 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997516116737 10000 qq266 qq259
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq265
                                                                     have qq268 := HeckeWeil.Money.payLeaf 0 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1
                                                                     have qq269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq268
                                                                     have qq270 := HeckeWeil.Money.payLeft _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq269
                                                                     have qq271 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq270)
                                                                     let qq272 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975160799270000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233 + qq251
                                                                     have qq273 := HeckeWeil.Money.payScale 2867199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997516116737 6932 qq266 qq272 1 qq271
                                                                     have qq274 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq267 qq273 HeckeWeil.Money.LogConst.upper
                                                                     have qq275 := HeckeWeil.Money.stepLT _ _ _ qq246 (HeckeWeil.Money.stepTT _ _ _ qq261 qq274)
                                                                     have qq276 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq205 qq230) qq275
                                                                     have qq277 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000 1331470000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq277
                                                                     have qq279 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq278
                                                                     have qq280 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq279)
                                                                     let qq281 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq233
                                                                     let qq282 := qq281 + qq251
                                                                     have qq283 := HeckeWeil.Money.payScale 70000 19021 qq282 qq272 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq280
                                                                     have qq284 := HeckeWeil.Money.payRight _ _ _ qq281 _ (@HeckeWeil.Money.payRight 286720000 qq146 _ qq250 _ (@HeckeWeil.Money.payRight 286720000 qq114 _ qq145 _
                                                                       (@HeckeWeil.Money.payRight 286720000 _ _ qq113 _ qq98)))
                                                                     have qq285 := HeckeWeil.Money.payScale 70000 4096 qq282 (qq281 + (qq250 + (qq145 + (qq113 + (HeckeWeil.Money.scale 573440000 (Real.log (Real.exp
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 286720000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq284
                                                                     have qq286 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                                     have qq287 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq283 qq285 qq286
                                                                     have qq288 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq113 _ qq73)
                                                                     have qq289 := HeckeWeil.Money.payRight _ _ _ qq281 _ (HeckeWeil.Money.payRight _ _ _ qq250 _ qq288)
                                                                     have qq290 := HeckeWeil.Money.payRight _ _ _ qq281 _ (@HeckeWeil.Money.payRight 286720000 _ _ qq250 qq35 (@HeckeWeil.Money.payRight 286720000 _ qq37 qq145 qq35
                                                                       (@HeckeWeil.Money.payLeft 286720000 qq113 qq36 _ qq35 (HeckeWeil.Money.payLeaf 0 286720000 qq35))))
                                                                     have qq291 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 qq290 (@HeckeWeil.Money.DB.logPosLe _ qq30 (@Real.exp_pos _) qq139)
                                                                     have qq292 := HeckeWeil.Money.payLeft _ _ _ qq16 _ (HeckeWeil.Money.payLeaf 0 286720000 qq13)
                                                                     have qq293 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq292)
                                                                     let qq294 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq33 + qq37
                                                                     let qq295 := qq250 + qq294
                                                                     have qq299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq158) _ (HeckeWeil.Money.payLeaf 0 1 qq31)
                                                                     have qq300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq299
                                                                     have qq301 := HeckeWeil.Money.payRight _ _ _ qq173 _ (HeckeWeil.Money.payLeaf 1 1 qq158)
                                                                     have qq302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq301
                                                                     have qq307 := fun (qq296 : qq158 = qq31) (qq297 : qq158 ≤ qq4) => have qq303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq300 qq302 (HeckeWeil.Money.flipEq _ _ qq296) :);
                                                                       have qq306 := (fun (qq298 : qq4 < qq31) => have qq304 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq158 qq4 qq302
                                                                       (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq297) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq31 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                                       (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq300 qq298) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq303 qq304) :) :); (HeckeWeil.Money.refuteLt _ _ qq306 :)
                                                                     have qq308 := HeckeWeil.Money.protectCut _ qq307 (HeckeWeil.Money.DB.rpLog _ _ _ qq190 qq191) qq189
                                                                     have qq309 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq31) _ _ _ (HeckeWeil.Money.Bridge.right qq4)
                                                                       (HeckeWeil.Money.DB.mulPP _ _ qq132 qq140) qq308
                                                                     have qq310 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 286720000 _ _ qq281 qq32 (@HeckeWeil.Money.payRight 286720000 _ _ qq250 qq32
                                                                       (@HeckeWeil.Money.payLeft 286720000 _ qq145 qq37 qq32 qq121))) (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq293) qq309
                                                                     have qq311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                                       (HeckeWeil.Money.payRight _ _ _ qq148 _ qq41)
                                                                     have qq312 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq17 _ qq311)
                                                                     have qq313 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000 2457600000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq314 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log 1)) _ qq313
                                                                     have qq315 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq314
                                                                     let qq316 := qq17 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq148 + qq11))
                                                                     have qq317 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payLeft _ _ _ qq316 _ qq315)
                                                                     let qq318 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq316
                                                                     have qq319 := HeckeWeil.Money.payScale 1228800000 2
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975159467800000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1228800000 (Real.log 1)) + qq316 + qq295) (qq318 + qq295) (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) qq317
                                                                     have qq320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1228800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 1228800000 qq26)
                                                                     have qq321 := HeckeWeil.Money.payLeft _ _ _ qq294 _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq320)
                                                                     have qq322 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq319 (HeckeWeil.Money.payRight _ _ _ qq318 _ qq321)
                                                                     have qq323 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) qq228
                                                                     have qq324 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq6) qq323
                                                                     let qq327 := qq22 + qq22
                                                                     let qq329 := qq25 + qq327
                                                                     let qq331 := qq22 + qq25
                                                                     let qq333 := qq329 + qq331
                                                                     let qq337 := HeckeWeil.Money.scale 4 qq25
                                                                     let qq338 := HeckeWeil.Money.scale 0 qq22
                                                                     let qq339 := HeckeWeil.Money.scale 1 qq327
                                                                     let qq340 := qq337 + qq339
                                                                     let qq341 := HeckeWeil.Money.scale 1 qq329
                                                                     let qq342 := HeckeWeil.Money.scale 1 qq331
                                                                     let qq343 := qq341 + qq342
                                                                     let qq344 := HeckeWeil.Money.scale 1 qq333
                                                                     let qq345 := HeckeWeil.Money.scale 1 qq9
                                                                     let qq346 := qq344 + qq345
                                                                     let qq347 := qq343 + qq346
                                                                     let qq348 := qq338 + qq340 + qq347
                                                                     let qq349 := HeckeWeil.Money.scale 8 qq22
                                                                     let qq350 := qq349 + qq340
                                                                     have qq351 := HeckeWeil.Money.payScale 2 4 qq348 (qq350 + qq347) qq22 (@HeckeWeil.Money.payLeft 8 _ _ _ qq22 (@HeckeWeil.Money.payLeft 8 _ _ _ qq22
                                                                       (@HeckeWeil.Money.payLeaf 0 8 qq22)))
                                                                     have qq352 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (@HeckeWeil.Money.payRight 2 qq340 _ qq338 qq25 (@HeckeWeil.Money.payLeft 2 qq337 _ qq339 qq25
                                                                       (@HeckeWeil.Money.payLeaf 4 2 qq25)))
                                                                     let qq353 := HeckeWeil.Money.scale 6 qq25
                                                                     have qq354 := HeckeWeil.Money.payScale 2 1 qq348 (qq338 + (qq353 + qq339) + qq347) qq25 qq352
                                                                     have qq356 := HeckeWeil.Money.payLeft _ _ _ qq347 _ (@HeckeWeil.Money.payRight 1 _ _ qq338 qq327 (@HeckeWeil.Money.payRight 1 _ qq339 qq353 qq327
                                                                       (@HeckeWeil.Money.payLeaf 0 1 qq327)))
                                                                     let qq357 := HeckeWeil.Money.scale 0 qq327
                                                                     let qq358 := qq353 + qq357
                                                                     have qq359 := HeckeWeil.Money.payLeft _ _ _ qq358 _ (HeckeWeil.Money.payLeaf 0 1 qq22)
                                                                     have qq360 := HeckeWeil.Money.payLeft _ _ _ qq358 _ (HeckeWeil.Money.payLeaf 1 1 qq22)
                                                                     have qq361 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq359) (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq360)
                                                                     let qq363 := HeckeWeil.Money.scale 2 qq22
                                                                     have qq364 := HeckeWeil.Money.payRight _ _ _ (qq363 + qq358) _ (@HeckeWeil.Money.payLeft 1 _ qq343 qq346 qq329 (@HeckeWeil.Money.payLeft 1 _ qq341 qq342 qq329
                                                                       (@HeckeWeil.Money.payLeaf 0 1 qq329)))
                                                                     have qq365 := HeckeWeil.Money.payLeft _ _ _ qq357 _ (HeckeWeil.Money.payLeaf 6 1 qq25)
                                                                     let qq366 := HeckeWeil.Money.scale 0 qq329
                                                                     let qq367 := qq366 + qq342 + qq346
                                                                     have qq368 := HeckeWeil.Money.payLeft _ _ _ qq367 _ (HeckeWeil.Money.payRight _ _ _ qq363 _ qq365)
                                                                     let qq369 := HeckeWeil.Money.scale 7 qq25
                                                                     have qq370 := HeckeWeil.Money.payRight _ _ _ qq369 _ (HeckeWeil.Money.payLeaf 0 1 qq327)
                                                                     have qq371 := HeckeWeil.Money.payLeft _ _ _ qq367 _ (HeckeWeil.Money.payRight _ _ _ qq363 _ qq370)
                                                                     have qq373 := HeckeWeil.Money.payRight _ _ _ (qq363 + (qq369 + qq339)) _ (@HeckeWeil.Money.payLeft 1 _ _ qq346 qq331 (@HeckeWeil.Money.payRight 1 _ qq342 qq366 qq331
                                                                       (@HeckeWeil.Money.payLeaf 0 1 qq331)))
                                                                     let qq374 := HeckeWeil.Money.scale 3 qq22
                                                                     have qq375 := HeckeWeil.Money.payRight _ _ _ qq374 _ (@HeckeWeil.Money.payLeft 1 qq369 _ qq339 qq25 (@HeckeWeil.Money.payLeaf 7 1 qq25))
                                                                     let qq376 := HeckeWeil.Money.scale 0 qq331
                                                                     let qq377 := qq366 + qq376
                                                                     have qq378 := HeckeWeil.Money.payLeft _ _ _ (qq377 + qq346) _ qq375
                                                                     have qq379 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ qq22 (@HeckeWeil.Money.payLeft 1 qq363 _ _ qq22
                                                                       (@HeckeWeil.Money.payLeaf 2 1 qq22))) qq378
                                                                     have qq382 := HeckeWeil.Money.payLeft _ _ _ qq345 _ (HeckeWeil.Money.payLeaf 0 1 qq333)
                                                                     let qq383 := HeckeWeil.Money.scale 8 qq25 + qq339
                                                                     let qq384 := qq374 + qq383
                                                                     have qq385 := HeckeWeil.Money.payRight _ _ _ qq384 _ (HeckeWeil.Money.payRight _ _ _ qq377 _ qq382)
                                                                     have qq386 := HeckeWeil.Money.payLeft _ _ _ qq376 _ (HeckeWeil.Money.payLeaf 0 1 qq329)
                                                                     let qq387 := HeckeWeil.Money.scale 0 qq333
                                                                     let qq388 := qq387 + qq345
                                                                     have qq389 := HeckeWeil.Money.payLeft 1 qq377 (qq341 + qq376) qq388 qq329 qq386
                                                                     have qq390 := HeckeWeil.Money.payRight _ _ _ qq341 _ (HeckeWeil.Money.payLeaf 0 1 qq331)
                                                                     have qq391 := HeckeWeil.Money.payLeft 1 (qq341 + qq376) qq343 qq388 qq331 qq390
                                                                     have qq392 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq384 _ qq389) (HeckeWeil.Money.payRight _ _ _ qq384 _ qq391)
                                                                     have qq394 := HeckeWeil.Money.payRight _ _ _ qq387 _ (HeckeWeil.Money.payLeaf 0 1 qq9)
                                                                     have qq395 := HeckeWeil.Money.payRight _ _ _ qq384 _ (HeckeWeil.Money.payRight _ _ _ qq343 _ qq394)
                                                                     let qq397 := qq343 + (qq344 + HeckeWeil.Money.scale 0 qq9)
                                                                     have qq398 := HeckeWeil.Money.payLeft _ _ _ qq383 _ (HeckeWeil.Money.payLeaf 3 5 qq22)
                                                                     have qq400 := HeckeWeil.Money.payRight _ _ _ qq349 _ (@HeckeWeil.Money.payLeft 4 qq337 _ qq339 qq25 (@HeckeWeil.Money.payLeaf 4 4 qq25))
                                                                     have qq401 := HeckeWeil.Money.payScale 1 4 (qq350 + qq397) (qq349 + qq383 + qq397) qq25 (HeckeWeil.Money.payLeft _ _ _ qq397 _ qq400)
                                                                     have qq402 := HeckeWeil.Money.payRight _ _ _ qq350 _ (@HeckeWeil.Money.payRight 1 _ qq346 qq343 qq9 (@HeckeWeil.Money.payRight 1 _ qq345 qq344 qq9
                                                                       (HeckeWeil.Money.payLeaf 0 1 qq9)))
                                                                     have qq407 := fun (qq325 : HeckeWeil.Money.scale 1 qq25 = HeckeWeil.Money.scale 4 qq22) (qq326 : qq327 = qq327) (qq328 : qq329 = qq329) (qq330 : qq331 = qq331)
                                                                       (qq332 : qq333 = qq333) (qq334 : qq9 < qq333) (qq335 : 0 < qq22) => have qq355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq351 qq354 (@HeckeWeil.Money.flipEq _ _ qq325) :);
                                                                       have qq362 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq356 qq361 (HeckeWeil.Money.weakenEq _ _ qq326) :); have qq372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq364
                                                                       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq368 qq371) (HeckeWeil.Money.weakenEq _ _ qq328) :); have qq380 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq373 qq379
                                                                       (HeckeWeil.Money.weakenEq _ _ qq330) :); have qq381 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq355 qq362)
                                                                       (HeckeWeil.Money.stepLL _ _ _ qq372 qq380) :); have qq393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq385 qq392 (HeckeWeil.Money.weakenEq _ _ qq332) :);
                                                                       have qq396 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq395 (@HeckeWeil.Money.payRight 1 _ _ qq384 qq333 (@HeckeWeil.Money.payRight 1 _ _ qq343 qq333
                                                                       (@HeckeWeil.Money.payLeft 1 qq387 qq344 _ qq333 (HeckeWeil.Money.payLeaf 0 1 qq333)))) qq334 :); have qq399 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                       (HeckeWeil.Money.payZero 5 (qq384 + qq397)) (HeckeWeil.Money.payLeft _ _ _ qq397 _ qq398) qq335 :); have qq406 := (fun (qq336 : qq337 ≤ qq9) =>
                                                                       have qq403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq401 qq402 qq336 :); have qq404 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq393 qq396)
                                                                       (HeckeWeil.Money.stepTL _ _ _ qq399 qq403) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq381 qq404) :) :); (HeckeWeil.Money.refuteLe _ _ qq406 :)
                                                                     have qq408 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                                     have qq409 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                                     have qq410 := HeckeWeil.Money.NormLemma.tr _ _ _ qq409 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                                     have qq411 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq410
                                                                     have qq412 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                                     have qq413 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq411 qq412)
                                                                     have qq414 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq5 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _
                                                                       (@HeckeWeil.Money.NormLemma.rr qq4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq413
                                                                     have qq415 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq414)
                                                                     have qq416 := HeckeWeil.Money.NormLemma.tr _ _ _ qq415 (HeckeWeil.Money.NormLemma.ti1' qq22)
                                                                     have qq417 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq4 * 100) (1 / 3)))) _ qq408 qq416
                                                                     have qq418 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq417
                                                                     have qq419 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq417 qq417
                                                                     have qq420 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq418 qq419
                                                                     have qq421 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq417 qq418
                                                                     have qq422 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq420 qq421
                                                                     have qq423 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                                                                     have qq424 := HeckeWeil.Money.NormLemma.tr _ _ _ qq423 (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                                     have qq425 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq424
                                                                     have qq426 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                                                                     have qq427 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 10) (HeckeWeil.Money.NormLemma.tr _ _ _ qq425 qq426)
                                                                     have qq428 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq5 (@HeckeWeil.Money.NormLemma.co₂ _ qq4 qq4 _ _
                                                                       (@HeckeWeil.Money.NormLemma.rr qq4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq4 _)) qq427
                                                                     have qq429 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq428)
                                                                     have qq430 := HeckeWeil.Money.NormLemma.tr _ _ _ qq429 (HeckeWeil.Money.NormLemma.ti1' qq9)
                                                                     have qq431 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 10))
                                                                     have qq432 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq4 * 100) (1 / 10)))) _ qq431 qq430
                                                                     have qq433 := HeckeWeil.Money.Translate.r_le qq3 (fogV u) _ _ qq422 qq432
                                                                     have qq438 := HeckeWeil.Money.payLeaf 942080000 286720000 (Real.log 1)
                                                                     have qq439 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq438
                                                                     have qq440 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq439
                                                                     let qq441 := qq29 + qq294
                                                                     have qq442 := HeckeWeil.Money.payLeft _ _ _ qq441 _ (HeckeWeil.Money.payLeft _ _ _ qq316 _ qq440)
                                                                     have qq443 := HeckeWeil.Money.payLeaf 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000 573440000 (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq444 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 942080000 (Real.log 1)) _ qq443
                                                                     have qq445 := HeckeWeil.Money.payRight _ _ _
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq444
                                                                     have qq446 := HeckeWeil.Money.payLeft _ _ _ qq441 _ (HeckeWeil.Money.payLeft _ _ _ qq316 _ qq445)
                                                                     let qq447 := HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975162498840000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq316
                                                                     have qq448 := HeckeWeil.Money.payScale 286720000 2
                                                                       (HeckeWeil.Money.scale 19875430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982781721220884 1 + HeckeWeil.Money.scale 286720000
                                                                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975161925400000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 942080000 (Real.log 1)) + qq316 + qq441) (qq447 + qq441) (Real.log
                                                                       (HeckeWeil.Money.NormLemma.qp 1 0)) qq446
                                                                     have qq449 := HeckeWeil.Money.payRight _ _ _ qq29 _ (@HeckeWeil.Money.payLeft 286720000 _ qq34 qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq112))
                                                                     have qq450 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq448 (HeckeWeil.Money.payRight _ _ _ qq447 _ qq449)
                                                                     have qq451 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                                     have qq457 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                                     have qq461 := fun (qq452 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq453 : HeckeWeil.Money.scale 10000
                                                                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq455 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                       (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _)))
                                                                       (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq452 :);
                                                                       have qq456 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq453 :); have qq460 := (fun (qq454 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                                       have qq458 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                                       (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq457 qq454 :); have qq459 := (HeckeWeil.Money.stepTT _ _ _ qq455 (HeckeWeil.Money.stepTT _ _ _ qq456 qq458) :);
                                                                       (HeckeWeil.Money.crash _ qq459 :) :); (HeckeWeil.Money.refuteLt _ _ qq460 :)
                                                                     have qq462 := HeckeWeil.Money.protectCut _ qq461 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                                     have qq463 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                                       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq451 2) HeckeWeil.Money.DB.onePos qq462
                                                                     have qq464 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq442 qq450 qq463
                                                                     have qq468 := fun (qq1 : ¬qq3 ≤ fogV u) => have qq434 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq433 qq1) :);
                                                                       have qq435 := (HeckeWeil.Money.protectCut _ qq407 (HeckeWeil.Money.DB.mulScale 3 0 qq22) (HeckeWeil.Money.NormLemma.rr qq327) (HeckeWeil.Money.NormLemma.rr qq329)
                                                                       (HeckeWeil.Money.NormLemma.rr qq331) (HeckeWeil.Money.NormLemma.rr qq333) qq434 qq243 :); have qq436 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                                       (HeckeWeil.Money.Bridge.right qq9) _ qq337 _ (@HeckeWeil.Money.Bridge.dyadic _ qq25 qq26 (@HeckeWeil.Money.Bridge.right qq25) 2) qq324 qq435 :);
                                                                       have qq437 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq312) qq322 qq436 :); have qq465 := (HeckeWeil.Money.stepLT _ _ _ qq310
                                                                       (HeckeWeil.Money.stepTL _ _ _ qq437 qq464) :); have qq466 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq287 qq291) qq465 :);
                                                                       have qq467 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq77 qq196) (HeckeWeil.Money.stepTT _ _ _ qq276 qq466) :); (HeckeWeil.Money.crash _ qq467 :)
                                                                     exact Classical.byContradiction qq468)))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
