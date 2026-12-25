-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Ledge

/- Modified from ShaFiniteness.Activation.LedgeSize; see also credits in ShaFiniteness. -/

/-!
# The floor affects few jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA ParamV OAI.NumberTheory.HeckeWeil.AR Op

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

private lemma count_tail (j k N : ℕ) [NeZero N] :
    Nat.card {i : Fin j // ledgeBin N k i ≠ none} ≤ k := by
  have h (i : {i : Fin j // ledgeBin N k i ≠ none}) : j - i.val.val < k := by
    by_contra e
    exact i.property (by rw [ledgeBin, dif_neg e])
  refine le_trans (Nat.card_le_card_of_injective (fun i => (⟨_,h i⟩ : Fin k))
    (fun i i' e => Subtype.ext (Fin.ext ?_))) (Nat.card_fin k).le
  have : j - i.val.val = j - i'.val.val := Fin.mk.inj e
  omega

private lemma tail_rank (N : ℕ) [NeZero N] :
    (blocks (W.bins N) {i | i ≠ none} : D.script.R).rank ≤ 2 / u.L ^ 3 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q2 := 2 / L u ^ 3
   have q3 := @congrArg _ Prop _ _ (fun (_a : Obj.El (Arr D.S (fixed (Option (Fin N))))) => rank (K := (ActDataV.script D).K) (G := Gate) (blocks _a {i : Option (Fin N) | i ≠ none}) ≤ q2) (@bins.eq_1 u D s W _ qi1)
   let q4 := D.n
   let q5 := j u q4 s none
   let q6 := HFin q5
   let q7 := k u q4 s
   let q8 := ledgeBins N q5 q7
   have q9 := @inflate_blocks q6 (instHIdxHFin q5) ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (Option (Fin N)) q8 ({i | i ≠ none}) ((ActDataV.script D).S) D.idx (fl W)
   have q10 := @congrArg _ Prop _ _ (fun _a => rank _a ≤ q2) (Eq.symm q9)
   have q11 := @rank_inflate _ q6 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) (fl W) Gate.instGroup _ (instHIdxHFin q5) (Spectator.ne D.toSpectator) (blocks q8 {i | i ≠ none})
   have q12 := id (@congrArg _ Prop _ _ (fun _a => _a ≤ q2) q11)
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 := hcard q6
   let q15 : (Hy ℝ) := hnatCast q14
   let q16 := Arr q6 (fixed (Option (Fin N)))
   let q17 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6
   let q18 := IPred q6
   have q19 := @blocks._proof_1 q6 (Option (Fin N)) q8 ({i | i ≠ none})
   let q20 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Option (Fin N))) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ {i | i ≠ none}) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option
     (Fin N)) q16 q17 q8) q18 q19
   have q21 := @rawRank_mask q6 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (instHIdxHFin q5) q20
   have q22 := @congrArg _ Prop _ _ (fun _a => hnatCast _a / q15 ≤ std q2) q21
   have q26 := j_sized u (Spectator.large D.toSpectator) (@pos u D s W) none
   let q27 : (Hy ℝ) := hnatCast q4
   let q28 := std (jScale u s none)
   let q31 := fixed ℝ
   have q43 := k_sized u (Spectator.large D.toSpectator) (@pos u D s W)
   let q44 := s * L u ^ 2
   let q50 := q27 * std q44
   let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) q18 q17 q20
   have q76 := fun (q61 : ShelfModel.Stage) => have q74 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q61 q6 q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ q62
     (@Transfer.Prog.models_empty q61) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q64 (@Transfer.tr_std q61 Type Prop) :);
     have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q73 := (fun (q67 : Reidx q61) (q68 : (i : ShelfModel.Sample) → q62 (q67.run i) → Prop) (q69 : Rep q67.stage q20 q68) =>
     have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.2 → Prop) q18 _ q20 _ q68 q70 q69 :); have q72 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q71 (@Transfer.tr_std q67.stage Type ℕ) :); (Transfer.doneBase q67.stage _ q72 :) :);
     (Transfer.discharge _ _ q18 _ _ q66 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 1) Type) q74 :)
   have q77 := Transfer.doneClose _ _ q76
   let q78 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q60 (fixed ℕ) q77
   let q79 : (Hy ℝ) := hnatCast q78
   have q80 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q79 q15
   have q102 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ Real.instIsStrictOrderedRing
   have q103 := @MulPosReflectLE.toMulPosReflectLT _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q102)
   have q104 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q105 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   let q113 := Real.log (Nat.cast (R := ℝ) (Param.r u.base))
   let q114 := HeckeWeil.Money.NormLemma.qp 99 0 * q113
   let q115 := q114 ^ 3
   let q116 := q115⁻¹
   let q117 := Real.log q116
   let q118 := HeckeWeil.Money.scale 1 q117
   let q119 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q116)
   let q120 := HeckeWeil.Money.scale 1 q119
   let q126 := Real.log q114
   let q127 := HeckeWeil.Money.scale 5 q126
   let q128 := Real.log q115
   have q129 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeaf 0 1 q128)
   have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q129
   let q137 := q114 ^ 5
   let q138 := Real.log q137
   let q144 := q114 ^ 2
   let q145 := Real.log q144
   let q146 := HeckeWeil.Money.scale 1 q145
   let q156 := HeckeWeil.Money.scale 0 q128
   have q157 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeaf 5 3 q126)
   have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q157
   let q160 := HeckeWeil.Money.scale 8 q126
   have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 1 q156 _ q160 q128 (HeckeWeil.Money.payLeaf 0 1 q128))
   let q165 := HeckeWeil.Money.scale 1 q128
   let q166 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q160 + q165)
   let q170 := HeckeWeil.Money.scale 2 q117 + q120
   have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 5 _ q160 q165 q126 (@HeckeWeil.Money.payLeaf 3 5 q126))
   have q185 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q114 5)
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 2 _ q127 q165 q126 (@HeckeWeil.Money.payLeaf 3 2 q126))
   let q195 := q127 + q165
   let q196 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q195
   let q210 := Nat.cast (R := ℝ) u.base.t
   let q211 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q210
   let q213 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q210)
   let q216 := HeckeWeil.Money.scale 1 q114
   let q218 := HeckeWeil.Money.scale 100 q211 + HeckeWeil.Money.scale 100 q213
   let q219 := HeckeWeil.Money.scale 0 q113 + q216 + q218
   have q220 := HeckeWeil.Money.payScale 1 100 q219 (HeckeWeil.Money.scale 100 q113 + q216 + q218) q113 (@HeckeWeil.Money.payLeft 100 _ _ _ q113 (@HeckeWeil.Money.payLeft 100 _ _ q216 q113 (@HeckeWeil.Money.payLeaf 0 100 q113)))
   have q221 := HeckeWeil.Money.payScale 1 1 q219 (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114 + q218) q114 (@HeckeWeil.Money.payLeft 1 _ _ q218 q114 (@HeckeWeil.Money.payRight 1 q216 _ _ q114
     (@HeckeWeil.Money.payLeaf 1 1 q114)))
   have q223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q213) _ (HeckeWeil.Money.payLeaf 0 100 q211)
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114) _ q223
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q211) _ (HeckeWeil.Money.payLeaf 100 100 q213)
   have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114) _ q225
   have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q113) _ (HeckeWeil.Money.payLeaf 1 1 q114)
   have q230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q211 + HeckeWeil.Money.scale 100 q213) _ q229
   have q231 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q113 + q216 + (HeckeWeil.Money.scale 0 q211 + HeckeWeil.Money.scale 100 q213))
   have q235 := fun (q209 : 0 < q211) (q212 : q213 ≤ q113) (q214 : q213 = q211) (q215 : q216 = HeckeWeil.Money.scale 100 q113) => have q222 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q220 q221 (HeckeWeil.Money.flipEq _ _ q215) :);
     have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 q226 (HeckeWeil.Money.flipEq _ _ q214) :); have q228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q226 (@HeckeWeil.Money.payLeft 100 _ _ _ q113 (@HeckeWeil.Money.payLeft 100 _ _ _ q113
     (@HeckeWeil.Money.payLeaf 0 100 q113))) q212 :); have q234 := (fun (q217 : q114 < 0) => have q232 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q230 q231 q217) (@HeckeWeil.Money.payLt 99 _ _ _ _ q211
     (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q218 _ q211 q223) q209) :); have q233 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q222 q227) (HeckeWeil.Money.stepLT _ _ _ q228 q232) :);
     (HeckeWeil.Money.crash _ q233 :) :); (HeckeWeil.Money.refuteLt _ _ q234 :)
   have q244 := fun (q236 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q237 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q239 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q236 :); have q240 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q237 :); have q243 := (fun (q238 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q241 := (HeckeWeil.Money.stepTL _ _ _ q240 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q238) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q239 q241) :) :);
     (HeckeWeil.Money.refuteLe _ _ q243 :)
   have q245 := HeckeWeil.Money.protectCut _ q244 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q246 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q247 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q248 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q247
   have q249 := HeckeWeil.Money.NormLemma.tr _ _ _ q248 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q249
   have q251 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q250) (HeckeWeil.Money.NormLemma.rr q210)
   have q252 := HeckeWeil.Money.Translate.yes _ _ q251 (Param.t_big u.base)
   have q253 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q252
   have q254 := HeckeWeil.Money.DB.rpPos _ q210 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q255 := HeckeWeil.Money.NormLemma.rr (Nat.cast (R := ℝ) (Param.r u.base))
   have q256 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q210 q210
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q210)))
   have q257 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q255 q256) (Param.r_eq u.base)
   have q258 := HeckeWeil.Money.DB.logPosLe _ _ q254 (HeckeWeil.Money.flipEq _ _ q257)
   have q259 := HeckeWeil.Money.NormLemma.ticomm q210 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q260 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q261 := HeckeWeil.Money.protectCut _ q235 (HeckeWeil.Money.DB.mulPP _ _ q245 q253) q258 (HeckeWeil.Money.DB.rpLog _ _ _ q259 q260) (HeckeWeil.Money.DB.mulScale 99 0 q113)
   have q262 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q114 1) q261
   have q263 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q115) q262
   have q264 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 1 0 q116) q263
   have q265 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q114 (@HeckeWeil.Money.NormLemma.co₂ _ q113 q113 _ _ (@HeckeWeil.Money.NormLemma.rr q113) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q113 _)) (HeckeWeil.Money.NormLemma.qp_nat 2)
   have q266 := HeckeWeil.Money.NormLemma.tr _ _ _ q265 (HeckeWeil.Money.NormLemma.rpnat q114 2)
   let q267 := q113 * 100
   have q268 := HeckeWeil.Money.NormLemma.tr _ (q267 ^ Nat.cast (R := ℝ) 3 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) q266
   have q269 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q268)
   have q270 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 (L u ^ 3 :)) q269
   let q282 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q195
   have q293 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q267 _ q114 (@HeckeWeil.Money.NormLemma.co₂ _ q113 q113 _ _ (@HeckeWeil.Money.NormLemma.rr q113) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q113 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q294 := HeckeWeil.Money.NormLemma.tr _ _ _ q293 (HeckeWeil.Money.NormLemma.rpnat q114 1)
   have q295 := HeckeWeil.Money.NormLemma.tr _ (q267 ^ Nat.cast (R := ℝ) 2 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) q294
   have q296 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q295
   have q297 := HeckeWeil.Money.NormLemma.tr _ _ _ q296 (HeckeWeil.Money.NormLemma.ticomm s q144)
   have q327 := fun (q322 : 0 < q144) (q323 : 0 ≤ q114) => have q326 := (fun (q324 : q114 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q323 q324) q322 :); (HeckeWeil.Money.refuteLe _ _ q326 :)
   have q350 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q369 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q267 _ q114 (@HeckeWeil.Money.NormLemma.co₂ _ q113 q113 _ _ (@HeckeWeil.Money.NormLemma.rr q113) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q113 _)) (HeckeWeil.Money.NormLemma.qp_nat 4)
   have q370 := HeckeWeil.Money.NormLemma.tr _ _ _ q369 (HeckeWeil.Money.NormLemma.rpnat q114 4)
   have q371 := HeckeWeil.Money.NormLemma.tr _ (q267 ^ Nat.cast (R := ℝ) 5 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 5) q370
   have q372 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q371
   have q373 := HeckeWeil.Money.NormLemma.tr _ _ _ q372 (HeckeWeil.Money.NormLemma.ticomm s q137)
   have q399 := fun (q23 : ShelfModel.Stage) => have q397 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q23 q4 q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q24 (@Transfer.Prog.models_empty q23) q25 :);
     have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q27 _ (fun i => Nat.cast (R := ℝ) (q24 i))
     (@Transfer.Prog.models_empty q23) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28 _ (fun i => jScale u s none) q32 (@Transfer.tr_std q23 ℝ (jScale u s none)) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
     (@instMulHy._proof_1 ℝ Real.instMul q27 q28) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (q27 * q28) _ (fun i => Nat.cast (R := ℝ) (q24 i) * jScale u s none) (@Transfer.Prog.models_empty q23) q34 :);
     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q29 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => upDy (Nat.cast (R := ℝ) (q24 i) * jScale u s none))
     (@Transfer.Prog.models_empty q23) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hnatCast q5) _ (fun i => Nat.cast
     (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 i) * jScale u s none))) q35 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q395 := (fun (q41 : Reidx q23) (q42 : ∀ (i : ShelfModel.Sample), Nat.cast
     (R := ℝ) (q24 (q41.run i)) * jScale u s none ≤ Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 (q41.run i)) * jScale u s none))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q24 (q41.run i))
     (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q25 q41) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q44) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy
     (Nat.cast (R := ℝ) (q24 (q41.run i)) * q44)) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q47 :); have q49 := (Transfer.Prog.models_push _
     (fun ρ => ℝ) q31 _ (hnatCast q7) _ (fun i => Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 (q41.run i)) * q44))) (@Transfer.Prog.models_empty q41.stage) q48 :); have q51 := (@Transfer.tr_std q41.stage ℝ (Nat.cast (R := ℝ) 2) :);
     have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 2 _ (fun i => Nat.cast (R := ℝ) 2) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q27
     (std q44)) _ (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q31 _ q27 _ _ (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q31
     (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q45)) (@Transfer.tr_std _ ℝ q44)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q50 _ (fun i => Nat.cast (R := ℝ) (q24 (q41.run i)) * q44) q52 q53 :);
     have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q50) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (2 * q50) _ (fun i => Nat.cast (R := ℝ) 2 * (Nat.cast (R := ℝ) (q24
     (q41.run i)) * q44)) q49 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q393 := (fun (q58 : Reidx q41.stage) (q59 : ∀ (i : ShelfModel.Sample), Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24
     (q41.run (q58.run i))) * q44)) ≤ Nat.cast (R := ℝ) 2 * (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * q44)) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => upDy (Nat.cast (R := ℝ) (q24 (q41.run
     (q58.run i))) * jScale u s none)) (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
     (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q25 q41) q58))) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ q6 _ (fun i => Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none))) (@Transfer.Prog.models_empty q58.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
     (fixed ℕ) _ q7 _ (fun i => upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * q44)) q81 (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q44) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
     (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q25 q41) q58))) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ledgeBins._proof_1 _ qi1 q5 q7) _ q84 :); have q86 := (@Transfer.Prog.models_push q58.stage
     ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Option (Fin N)) q16 q17 q8 (fun i => ⟨PUnit.unit, Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none))⟩) (fun i => ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run
     (q58.run i))) * q44))) q83 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) q18 _ q20 _ (fun i x => ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * q44)) x ∈ {i | i ≠ none}) q83
     (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q78 _ (fun (i : ShelfModel.Sample) =>
     Nat.card { i_1 : Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none)) // ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * q44)) i_1 ∈ {i : Option (Fin N) | i ≠ none} })
     (@Transfer.Prog.models_empty q58.stage) (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q87) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q78) _ q88 :); have q90 := (Transfer.Prog.models_push _
     (fun ρ => ℝ) q31 _ q79 _ (fun (i : ShelfModel.Sample) => Nat.cast (R := ℝ) (Nat.card { i_1 : Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none)) // ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run
                                                                                              (q58.run i))) * q44)) i_1 ∈ {i : Option (Fin N) | i ≠ none} })) (@Transfer.Prog.models_empty q58.stage) q89 :);
     have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q6) _ q83 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.card (Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run
     (q58.run i))) * jScale u s none)))) (@Transfer.Prog.models_empty q58.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
     ℝ) q31 _ q15 _ (fun i => Nat.cast (R := ℝ) (Nat.card (Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none))))) q90 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (q79 / q15) _ (fun
     (i : ShelfModel.Sample) => Nat.cast (R := ℝ) (Nat.card { i_1 : Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none)) // ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run
                                                                (q58.run i))) * q44)) i_1 ∈ {i : Option (Fin N) | i ≠ none} }) / Nat.cast (R := ℝ) (Nat.card (Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run i))) * jScale u s none)))))
     (@Transfer.Prog.models_empty q58.stage) (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q94) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (std q2) _ (fun i => q2) q95 (@Transfer.tr_std q58.stage ℝ q2) :);
     have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q96 :);
     have q391 : (∀ (q98 : ShelfModel.Sample), Nat.cast (R := ℝ) (Nat.card { i : Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run q98))) * jScale u s none)) // ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run
                                                                               (q58.run q98))) * q44)) i ∈ {i : Option (Fin N) | i ≠ none} }) / Nat.cast (R := ℝ) (Nat.card (Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run
       (q58.run q98))) * jScale u s none)))) ≤ q2) := (fun (q98 : ShelfModel.Sample) => let q99 := (Nat.cast (R := ℝ) (q24 (q41.run (q58.run q98))) :); let q100 := (upDy (q99 * q44) :); have q101 := (@congrArg _ Prop _ _ (fun (_a : ℕ) =>
     Nat.cast (R := ℝ) (Nat.card { i : Fin (upDy (q99 * jScale u s none)) // ledgeBin N q100 i ∈ {i : Option (Fin N) | i ≠ none} }) / Nat.cast (R := ℝ) _a ≤ q2) (Nat.card_fin (upDy (q99 * jScale u s none))) :);
     have q106 := (@Nat.cast_le _ _ _ q104 Real.instZeroLEOneClass q105 (Nat.card { i : Fin (upDy (q99 * jScale u s none)) // ledgeBin N q100 i ≠ none }) q100 :); have q107 := (@count_tail (upDy (q99 * jScale u s none)) q100 _ qi1 :);
     have q108 := (@Nat.cast_nonneg' _ _ _ q104 Real.instZeroLEOneClass (upDy (q99 * jScale u s none)) :); have q109 := (@div_le_div_of_nonneg_right _ _ _ q103 _ _ _ (Iff.mpr q106 q107) q108 :); have q110 := (@congrArg _ Prop _ _ (fun _a =>
     Nat.cast (R := ℝ) q100 / Nat.cast (R := ℝ) (upDy (q99 * _a)) ≤ q2) (jScale.eq_1 u s) :); let q112 := (Nat.cast (R := ℝ) (upDy (q99 * (s * L u ^ 5))) :); let q121 := (q112⁻¹ :); let q122 := (Real.log q121 :);
     let q123 := (HeckeWeil.Money.scale 1 q122 :); let q124 := (Real.log q112 :); let q125 := (q118 + q120 + (q123 + HeckeWeil.Money.scale 1 q124) :); let q131 := (Nat.cast (R := ℝ) q100 :); let q132 := (q121 * q131 :);
     let q133 := (Real.log q132 :); let q134 := (Real.log q131 :); let q135 := (HeckeWeil.Money.scale 1 q134 :); let q136 := (HeckeWeil.Money.scale 1 q133 + q135 :); let q139 := (q99 * s :); let q140 := (HeckeWeil.Money.scale 1
     (Real.log q139) :); let q141 := (HeckeWeil.Money.scale 1 q138 + q140 :); let q142 := (Real.log (q137 * q139) :); let q143 := (HeckeWeil.Money.scale 1 q142 :); let q147 := (q143 + q146 :); let q148 := (q144 * q139 :);
     let q149 := (HeckeWeil.Money.scale 1 (Real.log q148) :); let q150 := (HeckeWeil.Money.NormLemma.qp 1 0 * q148 :); let q151 := (Real.log q150 :); let q152 := (q149 + HeckeWeil.Money.scale 1 q151 :); let q153 := (q147 + q152 :);
     let q154 := (q136 + q141 + q153 :); have q155 := (HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q130) :); have q159 := (HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q158) :);
     have q161 := (HeckeWeil.Money.payScale 1 3 (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q127 + q156) + q125 + q154) (HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + (q160 + q156) + q125 + q154) q126 q159 :); have q162 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q155 q161 (@HeckeWeil.Money.weakenEq q128 _ (@HeckeWeil.Money.DB.powLog q114 3)) :);
     have q164 := (HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q163) :); have q167 := (HeckeWeil.Money.payLeft _ _ _ (q123 + HeckeWeil.Money.scale 1 q124) _ (@HeckeWeil.Money.payLeft 1 q118 _ q120 q117
     (@HeckeWeil.Money.payLeaf 1 1 q117)) :); have q168 := (HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q167) :); have q169 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q164) q168
     (@HeckeWeil.Money.flipEq q117 _ (@Real.log_inv q115)) :); have q171 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q124) _ (HeckeWeil.Money.payLeaf 0 1 q122) :); have q172 := (HeckeWeil.Money.payRight _ _ _ q166 _
     (HeckeWeil.Money.payRight _ _ _ q170 _ q171) :); have q173 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q122) _ (HeckeWeil.Money.payLeaf 0 1 q124) :); have q174 := (HeckeWeil.Money.payRight _ _ _ q166 _
     (HeckeWeil.Money.payRight _ _ _ q170 _ q173) :); have q175 := (HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q174) :); have q176 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q154 _ q172) q175 (@HeckeWeil.Money.weakenEq q122 _ (@Real.log_inv q112)) :); have q177 := (HeckeWeil.Money.stepLL _ _ _ q162 (HeckeWeil.Money.stepLL _ _ _ q169 q176) :);
     let q178 := (HeckeWeil.Money.scale 0 q124 :); let q179 := (q170 + (HeckeWeil.Money.scale 0 q122 + q178) :); have q181 := (HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q180) :);
     let q182 := (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3 q126 + q165) + q179 :); have q183 := (HeckeWeil.Money.payScale 1 5 (q182 + q154) (q166 + q179 + q154) q126 q181 :);
     have q184 := (HeckeWeil.Money.payLeft _ _ _ q153 _ (@HeckeWeil.Money.payRight 1 q141 _ q136 q138 (@HeckeWeil.Money.payLeft 1 _ _ q140 q138 (@HeckeWeil.Money.payLeaf 1 1 q138))) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q183
     (HeckeWeil.Money.payRight _ _ _ q182 _ q184) q185 :); let q187 := (HeckeWeil.Money.scale 2 q138 + q140 :); let q188 := (q136 + q187 :); have q189 := (HeckeWeil.Money.payRight _ _ _ q188 _ (@HeckeWeil.Money.payLeft 1 _ q147 q152 q145
     (@HeckeWeil.Money.payRight 1 _ q146 q143 q145 (@HeckeWeil.Money.payLeaf 0 1 q145))) :); let q191 := (q143 + HeckeWeil.Money.scale 0 q145 :); let q192 := (q191 + q152 :); let q193 := (q188 + q192 :);
     have q194 := (HeckeWeil.Money.payLeft _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q190) :); let q197 := (q196 + q179 :); have q198 := (HeckeWeil.Money.payScale 1 2 (q182 + q193) (q197 + q193) q126 q194 :);
     have q199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q182 _ q189) q198 (@HeckeWeil.Money.weakenEq q145 _ (@HeckeWeil.Money.DB.powLog q114 2)) :); have q200 := (HeckeWeil.Money.payLeft _ _ _ q192 _
     (@HeckeWeil.Money.payLeft 1 _ q136 q187 q133 (@HeckeWeil.Money.payLeft 1 _ _ q135 q133 (@HeckeWeil.Money.payLeaf 0 1 q133))) :); let q201 := (HeckeWeil.Money.scale 0 q133 :); let q202 := (q201 + q135 :);
     have q203 := (HeckeWeil.Money.payLeft _ _ _ (q202 + q187 + q192) _ (@HeckeWeil.Money.payRight 1 q179 _ q196 q122 (@HeckeWeil.Money.payRight 1 _ _ q170 q122 (@HeckeWeil.Money.payLeft 1 _ q123 q178 q122
     (HeckeWeil.Money.payLeaf 0 1 q122)))) :); have q204 := (HeckeWeil.Money.payLeft _ _ _ q192 _ (@HeckeWeil.Money.payLeft 1 q202 _ q187 q134 (@HeckeWeil.Money.payRight 1 q135 _ q201 q134 (@HeckeWeil.Money.payLeaf 1 1 q134))) :);
     let q205 := (q123 + q178 :); let q206 := (q170 + q205 :); let q207 := (q196 + q206 :); have q208 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q203 (HeckeWeil.Money.payRight _ _ _ q207 _ q204) :);
     have q271 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q132 (@HeckeWeil.Money.Translate.rdiv _ q112) (@HeckeWeil.Money.NormLemma.ticomm q131 q121)) q270 :);
     let q276 := (q201 + HeckeWeil.Money.scale 2 q134 :); let q277 := (q276 + q187 :); have q278 := (HeckeWeil.Money.payRight _ _ _ q277 _ (@HeckeWeil.Money.payRight 1 _ q152 q191 q151 (@HeckeWeil.Money.payRight 1 _ _ q149 q151
     (@HeckeWeil.Money.payLeaf 0 1 q151))) :); let q279 := (q149 + HeckeWeil.Money.scale 0 q151 :); have q280 := (HeckeWeil.Money.payLeft _ _ _ (q277 + (q191 + q279)) _ (@HeckeWeil.Money.payLeft 1 q196 _ q206 _
     (@HeckeWeil.Money.payLeft 1 _ _ q195 _ (@HeckeWeil.Money.payLeaf 1 1 _))) :); have q281 := (HeckeWeil.Money.payRight _ _ _ q277 _ (@HeckeWeil.Money.payRight 1 q279 _ q191 _ (@HeckeWeil.Money.payLeft 1 q149 _ _ _
     (@HeckeWeil.Money.payLeaf 1 1 _))) :); let q283 := (q282 + q206 :); have q284 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 (HeckeWeil.Money.payRight _ _ _ q283 _ q281) :); have q290 := (fun (q285 : 0 < q132) (q286 : 0 ≤ q121) =>
     have q289 := (fun (q287 : q131 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q286 q287) q285 :); (HeckeWeil.Money.refuteLe _ _ q289 :) :); have q291 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q112)
     (@HeckeWeil.Money.Translate.nn _ q112 (@HeckeWeil.Money.NormLemma.rr q112)) :); have q298 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q99) q297 :); have q299 := (HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.ticomm q99 _) (@HeckeWeil.Money.NormLemma.tr _ _ q148 (@HeckeWeil.Money.NormLemma.tiass q144 s q99) (@HeckeWeil.Money.NormLemma.co₂ _ q144 q144 _ q139 (@HeckeWeil.Money.NormLemma.rr q144)
     (@HeckeWeil.Money.NormLemma.ticomm s q99))) :); have q300 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q298 q299) :);
     have q301 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q131) q300 :); have q305 := (HeckeWeil.Money.payLeft _ _ _ q279 _ (@HeckeWeil.Money.payRight 1 _ q146 q143 q145 (@HeckeWeil.Money.payLeaf 0 1 q145)) :);
     have q306 := (HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payRight _ _ _ q277 _ q305) :); let q307 := (q147 + q279 :); have q308 := (HeckeWeil.Money.payLeft _ _ _ q307 _ (@HeckeWeil.Money.payRight 1 q187 _ q276 _
     (@HeckeWeil.Money.payRight 1 q140 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) :); have q309 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q306 (HeckeWeil.Money.payRight _ _ _ q283 _ q308) :); have q314 := (fun (q310 : 0 < q150) =>
     have q313 := (fun (q311 : q148 ≤ 0) => have q312 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q148) q311 :); (HeckeWeil.Money.absurdLe _ _ q312 q310 :) :); (HeckeWeil.Money.refuteLe _ _ q313 :) :);
     have q317 := (HeckeWeil.Money.payRight _ _ _ q276 _ (@HeckeWeil.Money.payLeft 1 _ _ q140 q138 (@HeckeWeil.Money.payLeaf 1 1 q138)) :); have q318 := (HeckeWeil.Money.payRight _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q307 _ q317) :);
     have q319 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q318 (HeckeWeil.Money.payRight _ _ _ q283 _ q308) :); let q320 := (q276 + q141 :); have q321 := (HeckeWeil.Money.payRight _ _ _ q320 _ (@HeckeWeil.Money.payLeft 1 q147 _ q279 q142
     (@HeckeWeil.Money.payLeft 1 q143 _ q146 q142 (@HeckeWeil.Money.payLeaf 1 1 q142))) :); have q333 := (fun (q328 : 0 < q148) (q329 : 0 ≤ q139) => have q332 := (fun (q330 : q144 ≤ 0) => HeckeWeil.Money.absurdLe _ _
     (HeckeWeil.Money.DB.mulBN _ _ q330 q329) q328 :); (HeckeWeil.Money.refuteLe _ _ q332 :) :); have q334 := (HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q99) :); have q335 := (HeckeWeil.Money.DB.mulNN _ _ q334
     (HeckeWeil.Money.relax _ _ (@pos u D s W)) :); have q343 := (fun (q338 : 0 < q148) (q339 : 0 ≤ q144) => have q342 := (fun (q340 : q139 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q339 q340) q338 :);
     (HeckeWeil.Money.refuteLe _ _ q342 :) :); let q348 := (HeckeWeil.Money.scale 2 q142 + q146 + q279 :); let q349 := (q320 + q348 :); have q351 := (HeckeWeil.Money.payLeft _ _ _ (q118 + q120 + q205) _
     (HeckeWeil.Money.payLeft _ _ _ q195 _ q350) :); have q352 := (HeckeWeil.Money.payRight _ _ _ q282 _ (@HeckeWeil.Money.payLeft 1 _ q170 q205 q117 (@HeckeWeil.Money.payLeft 1 q118 _ q120 q117 (@HeckeWeil.Money.payLeaf 1 1 q117))) :);
     have q353 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q351) (HeckeWeil.Money.payLeft _ _ _ q349 _ q352) :); have q354 := (HeckeWeil.Money.payRight _ _ _ q196 _ (@HeckeWeil.Money.payLeft 1 _ _ q205 q119
     (@HeckeWeil.Money.payRight 1 q120 _ q118 q119 (@HeckeWeil.Money.payLeaf 1 1 q119))) :); have q357 := (HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 1 q135 _ q201 q134 (@HeckeWeil.Money.payLeaf 1 1 q134)) :);
     let q358 := (q196 + (q118 + HeckeWeil.Money.scale 2 q119 + q205) :); have q359 := (HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q357) :); let q360 := (q202 + q141 :);
     have q361 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q142 + q146) _ (@HeckeWeil.Money.payRight 1 _ _ q149 q151 (@HeckeWeil.Money.payLeaf 0 1 q151)) :); have q362 := (HeckeWeil.Money.payRight _ _ _ q358 _
     (HeckeWeil.Money.payRight _ _ _ q360 _ q361) :); have q365 := (HeckeWeil.Money.payRight _ _ _ q360 _ (@HeckeWeil.Money.payLeft 1 q147 _ q152 q142 (@HeckeWeil.Money.payLeft 1 q143 _ q146 q142 (@HeckeWeil.Money.payLeaf 1 1 q142))) :);
     let q366 := (q360 + q153 :); have q367 := (HeckeWeil.Money.payRight _ _ _ (q118 + HeckeWeil.Money.scale 2 q119) _ (@HeckeWeil.Money.payRight 1 q178 _ q123 q124 (HeckeWeil.Money.payLeaf 0 1 q124)) :);
     have q368 := (HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payRight _ _ _ q196 _ q367) :); have q374 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q99) q373 :);
     have q375 := (HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q99 _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q137 s q99) (@HeckeWeil.Money.NormLemma.co₂ _ q137 q137 _ q139
     (@HeckeWeil.Money.NormLemma.rr q137) (@HeckeWeil.Money.NormLemma.ticomm s q99))) :); have q376 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q374 q375) (HeckeWeil.Money.NormLemma.rr q112) :);
     have q377 := (@congrArg _ Prop _ _ (fun _a => q99 * _a ≤ Nat.cast (R := ℝ) (upDy (q99 * _a))) (jScale.eq_1 u s) :); have q378 := (HeckeWeil.Money.Translate.yes _ _ q376 (Eq.mp q377 (q42 (q58.run q98))) :);
     have q381 := (HeckeWeil.Money.payLeft _ _ _ (q123 + HeckeWeil.Money.scale 1 q124) _ (@HeckeWeil.Money.payRight 1 q120 _ q118 q119 (@HeckeWeil.Money.payLeaf 1 1 q119)) :); have q382 := (HeckeWeil.Money.payLeft _ _ _ q366 _
     (HeckeWeil.Money.payRight _ _ _ q196 _ q381) :); have q383 := (HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payLeft 1 q201 _ q135 q133 (@HeckeWeil.Money.payLeaf 0 1 q133)) :); have q384 := (HeckeWeil.Money.payRight _ _ _
     (q196 + q125) _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q383) :); have q389 := (fun (q111 : ¬Nat.cast (R := ℝ) q100 / q112 ≤ q2) => have q272 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q271 q111) :);
     have q273 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q264 q272) :); have q274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q197 _ q200) q208 (HeckeWeil.Money.weakenEq _ _ q273) :);
     have q275 := (HeckeWeil.Money.stepLL _ _ _ q186 (HeckeWeil.Money.stepLL _ _ _ q199 q274) :); have q292 := (HeckeWeil.Money.protectCut _ q290 (HeckeWeil.Money.stepLT _ _ _ q264 q272) q291 :);
     have q302 := (HeckeWeil.Money.stepTL _ _ _ q292 (HeckeWeil.Money.Translate.yes _ _ q301 (q59 q98)) :); have q303 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q302) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q207 _ q278) q284 q303 :); have q315 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q314 q302) :); have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q283 _ q281) q309 (HeckeWeil.Money.weakenEq _ _ q315) :); have q336 := (HeckeWeil.Money.protectCut _ q333 (HeckeWeil.Money.protectCut _ q314 q302) q335 :); have q337 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.oddSame q114 2) (HeckeWeil.Money.protectCut _ q327 q336 q261) :); have q344 := (HeckeWeil.Money.protectCut _ q343 (HeckeWeil.Money.protectCut _ q314 q302) (HeckeWeil.Money.DB.evenNN q114 1) :);
     have q345 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q337 q344) :); have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q319 (HeckeWeil.Money.payRight _ _ _ q283 _ q321) (HeckeWeil.Money.flipEq _ _ q345) :);
     have q347 := (HeckeWeil.Money.stepLL _ _ _ q304 (HeckeWeil.Money.stepLL _ _ _ q316 q346) :); have q355 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q116 _ (HeckeWeil.Money.DB.scaleSame 1 0 q116)
     (@HeckeWeil.Money.DB.Same.pos q115 q116 (HeckeWeil.Money.DB.invSame q115) (@HeckeWeil.Money.DB.Same.pos q114 q115 (HeckeWeil.Money.DB.oddSame q114 1) (HeckeWeil.Money.protectCut _ q327 q336 q261)))) :);
     have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q353 (HeckeWeil.Money.payLeft _ _ _ q349 _ q354) (HeckeWeil.Money.flipEq _ _ q355) :); have q363 := (HeckeWeil.Money.DB.logPosLe _ _ q292 (HeckeWeil.Money.Translate.yes _ _ q301
     (q59 q98)) :); have q364 := (HeckeWeil.Money.stepLL _ _ _ q356 (HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q362 q363) :); have q379 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.mulPP _ _ q337 q344) q378 :);
     have q380 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q358 _ q365) q368 q379 :); have q385 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q116 _ (HeckeWeil.Money.DB.scaleSame 1 0 q116)
     (@HeckeWeil.Money.DB.Same.pos q115 q116 (HeckeWeil.Money.DB.invSame q115) (@HeckeWeil.Money.DB.Same.pos q114 q115 (HeckeWeil.Money.DB.oddSame q114 1) (HeckeWeil.Money.protectCut _ q327 q336 q261)))) q272 :);
     have q386 := (HeckeWeil.Money.stepLT _ _ _ q380 (HeckeWeil.Money.payLt _ _ _ _ _ _ q382 q384 q385) :); have q387 := (HeckeWeil.Money.stepLT _ _ _ q347 (HeckeWeil.Money.stepLT _ _ _ q364 q386) :);
     have q388 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q177 q275) q387 :); (HeckeWeil.Money.crash _ q388 :) :); have q390 := (Eq.mpr (id q110) (Classical.byContradiction q389) :); (Eq.mpr (id q101)
     (LE.le.trans q109 q390) :) :); (Transfer.doneBase q58.stage _ (Transfer.finish _ _ q97 q391) :) :); (Transfer.dischargeProof _ _ _ (Sized.upper q43) _ q57 q393 :) :); (Transfer.dischargeProof _ _ _ (Sized.lower q26) _ q40 q395 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q397 :)
   have q400 := @id (hnatCast (rawRank (K := (ActDataV.script D).K) (G := Gate) (blocks q8 {i : Option (Fin N) | i ≠ none})) / q15 ≤ std q2) (Eq.mpr (id q22) (Transfer.doneClose _ _ q399))
   have q401 := Iff.mpr (@HasSt.le _ _ _ (@instIsStrictOrderedRingHy ℝ _ _ Real.instIsStrictOrderedRing) _ _ _ _ q2 (@rank_hasSt q6 _ _ _ _ _ _) (@HasSt.of_std q2)) (@Growth.AlmostLE.of_le _ _ _ q13 2 _ _ q400)
   exact Eq.mpr (id q3) (Eq.mpr (id q10) (Eq.mpr q12 q401)))

variable [FlagTheory.{1}] {S : Square D.script} (t : Tape S) [t.Register]

lemma dist_shelf (N : ℕ) [NeZero N] :
    dist (W.shelf t N) (anchor (-C0)) ≤ 1 / u.L := by
  classical
  let b := t.blocks (W.bins N)
  let I := {i : Option (Fin N) | i ≠ none}
  have tail : len (b.mask I) ≤ 2 / u.L ^ 3 := by
    unfold b
    rw [t.blocks_mask, t.len_act_range (rat_blocks ..) (pure_blocks ..)]
    exact W.tail_rank N
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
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
                              have q23 := fun (q19 : q3⁻¹ < 0) => have q22 := (fun (q20 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q3 _ (@HeckeWeil.Money.DB.invSame q3) q20) q19 :);
                                (HeckeWeil.Money.refuteLe _ _ q22 :)
                              have q24 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q3 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (@HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                (@HeckeWeil.Money.NormLemma.ticomm q2 _))
                              have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q24
                              have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q27 := HeckeWeil.Money.NormLemma.tr _ (1 * (q2 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q26
                              have q28 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q27
                              have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                              have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)) :) _ q30
                              have q32 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 200 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                              have q34 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q35 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                              have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5
                                (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q5)))
                              have q37 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q35 q36) (Param.r_eq u.base)
                              have q38 := HeckeWeil.Money.DB.logPosLe _ _ q34 (HeckeWeil.Money.flipEq _ _ q37)
                              have q39 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ q16) (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ q4 q2 (@HeckeWeil.Money.payLeaf 0 100 q2))) q38
                              have q48 := fun (q40 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q41 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q43 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q40 :);
                                have q44 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q41 :); have q47 := (fun (q42 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q45 := (HeckeWeil.Money.stepTL _ _ _ q44 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q42) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q43 q45) :) :); (HeckeWeil.Money.refuteLe _ _ q47 :)
                              have q49 := HeckeWeil.Money.protectCut _ q48 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q51
                              have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q52 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q53
                              have q55 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q54) (HeckeWeil.Money.NormLemma.rr q5)
                              have q56 := HeckeWeil.Money.Translate.yes _ _ q55 (Param.t_big u.base)
                              have q57 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q56
                              have q58 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 q2 + q4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5) + HeckeWeil.Money.scale 100 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))) :)
                              have q59 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q13
                              have q60 := HeckeWeil.Money.payLt _ _ _ _ _ _ q58 q59 (HeckeWeil.Money.DB.mulPP _ _ q49 q57)
                              have q63 := fun (q1 : ¬0 ≤ 1 / L u) => have q29 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q28 q1) :); have q33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q31 q32
                                (HeckeWeil.Money.protectCut _ q23 q29) :); have q61 := (HeckeWeil.Money.stepTT _ _ _ q33 (HeckeWeil.Money.stepLT _ _ _ q39 q60) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q18 q61) :)
                              exact Classical.byContradiction q63))
  change dist (b.flag _) _ ^ 2 ≤ _
  rw [(b.fits_flag _).dist_sq (b.fits_anchor _)]
  refine le_trans (b := len (b.mask I) * (2 * C0)^2) ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 qi2
                                                             have q2 := @Tape.fullR (ActDataV.script D) S t
                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q4 := Real.log (Nat.cast (Param.r u.base))
                                                             let q5 := Real.log q4
                                                             let q6 := HeckeWeil.Money.scale 20480000 q5
                                                             let q7 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                             let q8 := Real.log q7
                                                             have q9 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 61440000 40960000 q8)
                                                             have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q9
                                                             have q11 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q10
                                                             let q12 := q7⁻¹
                                                             let q13 := HeckeWeil.Money.scale 40960000 (Real.log q12)
                                                             let q14 := Real.log (q12 ^ 2)
                                                             let q15 := len (Blocks.mask (Tape.blocks t (bins W N)) {i | i ≠ none})
                                                             let q16 := HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0 * q15
                                                             let q17 := Real.log q16
                                                             let q18 := HeckeWeil.Money.scale 20480000 q17
                                                             let q19 := Real.log q15
                                                             let q20 := HeckeWeil.Money.scale 20480000 q19
                                                             let q21 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + q20
                                                             let q22 := q18 + q21
                                                             let q23 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q13 + HeckeWeil.Money.scale 20480000 q14) + q22
                                                             let q24 := q7 ^ 3
                                                             let q25 := HeckeWeil.Money.scale 20480000 (Real.log q24)
                                                             let q26 := q24⁻¹
                                                             let q27 := Real.log q26
                                                             let q28 := HeckeWeil.Money.scale 20480000 q27
                                                             let q29 := HeckeWeil.Money.NormLemma.qp 1 0 * q26
                                                             let q30 := Real.log q29
                                                             let q31 := HeckeWeil.Money.scale 20480000 q30
                                                             let q32 := q25 + (q28 + q31)
                                                             let q33 : ℝ := Nat.cast u.base.t
                                                             let q34 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q33
                                                             let q35 := Real.log q34
                                                             let q36 := Real.log q33
                                                             let q37 := HeckeWeil.Money.scale 20480000 q35 + HeckeWeil.Money.scale 20480000 q36
                                                             let q38 := HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q37
                                                             let q39 := q32 + q38
                                                             let q40 := q39 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q41 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q11)
                                                             have q42 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log q12)
                                                             have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q14) _ q42
                                                             have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q43
                                                             let q45 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + (q6 + HeckeWeil.Money.scale 102400000 q8))
                                                             have q46 := HeckeWeil.Money.payRight _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q44)
                                                             have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q41) (HeckeWeil.Money.payLeft _ _ _ q40 _ q46) (@HeckeWeil.Money.flipEq _ _ (@Real.log_inv q7))
                                                             have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 20480000 _ _ q13 q14
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q14))
                                                             have q49 := HeckeWeil.Money.payRight _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q48)
                                                             have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 20480000 2 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q40 _ q46)) (HeckeWeil.Money.payLeft _ _ _ q40 _ q49)
                                                               (@HeckeWeil.Money.flipEq q14 _ (@HeckeWeil.Money.DB.powLog q12 2))
                                                             have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 61440000 _ _ q6 q8
                                                               (@HeckeWeil.Money.payLeaf 40960000 61440000 q8))
                                                             have q52 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q51
                                                             let q53 := q13 + HeckeWeil.Money.scale 40960000 q14
                                                             let q54 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q53
                                                             let q55 := q54 + q22
                                                             have q56 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q52)
                                                             let q57 := HeckeWeil.Money.scale 40960000 q8
                                                             let q58 := q6 + q57
                                                             let q59 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q58
                                                             let q60 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q55
                                                             have q61 := HeckeWeil.Money.payScale 20480000 3 (q60 + q40) (q45 + q55 + q40) q8 q56
                                                             have q62 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 20480000 q32 _ q38 _
                                                               (@HeckeWeil.Money.payLeft 20480000 q25 _ _ _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                                             have q63 := HeckeWeil.Money.payLe _ _ _ _ _ _ q61 (HeckeWeil.Money.payRight _ _ _ q60 _ q62) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.powLog q7 3))
                                                             have q64 := HeckeWeil.Money.stepLL _ _ _ q47 (HeckeWeil.Money.stepLL _ _ _ q50 q63)
                                                             have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log q24)) _ (@HeckeWeil.Money.payLeft 20480000 _ q28 q31 q27
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q27))
                                                             have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q65)
                                                             let q67 := HeckeWeil.Money.scale 0 q27
                                                             have q68 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log q24)
                                                             have q69 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ (q67 + q31) _ q68)
                                                             have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q69
                                                             have q71 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q60 _ q70)
                                                             have q72 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q60 _ q66) q71 (@HeckeWeil.Money.weakenEq q27 _ (@Real.log_inv q24))
                                                             have q73 := HeckeWeil.Money.payLeaf 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                             have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q73
                                                             have q75 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q74)
                                                             let q76 := q25 + (q67 + q31) + q38
                                                             let q77 := q76 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q78 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q55
                                                             let q79 := q78 + q77
                                                             have q80 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q79 (q60 + q77) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q77 _ q75)
                                                             have q81 := HeckeWeil.Money.payLeaf 20480000 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             have q82 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q81
                                                             have q83 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q82
                                                             have q84 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q83)
                                                             have q85 := HeckeWeil.Money.payScale 20480000 1 q79
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 40960000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q55 + q77)
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q77 _ q84)
                                                             have q86 := HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q85 (@HeckeWeil.Money.flipEq _ _
                                                               (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                             have q87 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             have q88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q87
                                                             have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q88
                                                             have q90 := HeckeWeil.Money.payRight _ _ _ q78 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q89)
                                                             have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q84) q90 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                             have q92 := HeckeWeil.Money.stepLL _ _ _ q72 (HeckeWeil.Money.stepLL _ _ _ q86 q91)
                                                             have q93 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log 1)
                                                             have q94 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q93)
                                                             let q95 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q96 := HeckeWeil.Money.payLeft _ _ _ q95 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q94)
                                                             have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ q96 (@HeckeWeil.Money.payZero 40960000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                             have q98 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payRight 20480000 _ q21 q18 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q20 _
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                                             let q99 := HeckeWeil.Money.scale 40960000 (Real.log 1) + q58
                                                             let q100 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q99
                                                             have q101 := HeckeWeil.Money.payLeft _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q98)
                                                             have q102 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                             have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q102
                                                             have q104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q103
                                                             have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q104
                                                             let q106 := q18 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + q20)
                                                             let q107 := q54 + q106
                                                             let q108 := q100 + q107
                                                             have q109 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q105)
                                                             let q110 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q111 := q108 + q110
                                                             have q112 := HeckeWeil.Money.payScale 20480000 1 (q108 + q95) q111 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q109
                                                             have q113 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))
                                                             have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 3 0))) _ q113
                                                             have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q114
                                                             have q116 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q115)
                                                             have q117 := HeckeWeil.Money.payLe _ _ _ _ _ _ q101 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 q116) (@HeckeWeil.Money.weakenEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 39999999999999999999999999999999999999999 9094947017729282379150390624 1 4398046511103 rfl))
                                                             have q118 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000 860160000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q118
                                                             have q120 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q119
                                                             have q121 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q99 _ q120)
                                                             have q122 := HeckeWeil.Money.payScale 20480000 42 q111
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q99 + q107 + q110) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q110 _ q121)
                                                             have q123 := HeckeWeil.Money.payLeaf 40960000 20480000 (Real.log 1)
                                                             have q124 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q123)
                                                             have q125 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q124)
                                                             have q126 := HeckeWeil.Money.payLe _ _ _ _ _ _ q116 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q122 q125) (@HeckeWeil.Money.weakenEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 4398046511103 1 42 0 rfl))
                                                             have q127 := HeckeWeil.Money.stepLL _ _ _ q97 (HeckeWeil.Money.stepLL _ _ _ q117 q126)
                                                             have q128 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                             have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q128
                                                             have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q129
                                                             have q131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q130
                                                             let q132 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 61440000 (Real.log 1) + q58) + q107
                                                             have q133 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q131)
                                                             let q134 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 81920000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q135 := HeckeWeil.Money.payScale 20480000 2 (q132 + q95) (q132 + q134) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q133
                                                             have q136 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log 1)
                                                             have q137 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q136)
                                                             have q138 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q137)
                                                             have q139 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 q95 q110 _ _ (HeckeWeil.Money.payRight _ _ _ q76 _ q105))
                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ q135 q138) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl))
                                                             have q140 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q140
                                                             have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q141
                                                             have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q142
                                                             let q144 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q59 + q107
                                                             have q145 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q143)
                                                             let q146 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 819200000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q147 := HeckeWeil.Money.payScale 40960000 10 (q144 + q95) (q144 + q146) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q145
                                                             have q148 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                                                             have q149 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q148)
                                                             have q150 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q149)
                                                             have q151 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 q95 q134 _ _ (HeckeWeil.Money.payRight _ _ _ q76 _ q131))
                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ q147 q150) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
                                                             have q152 := HeckeWeil.Money.payLeaf 798720000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q152
                                                             have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q153
                                                             have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q154
                                                             let q156 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + q58)
                                                             let q157 := q156 + q107
                                                             have q158 := HeckeWeil.Money.payRight _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q155)
                                                             let q159 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q160 := HeckeWeil.Money.payScale 20480000 1 (q157 + q159) (q157 + (q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 819200000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q158
                                                             have q161 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                             have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q161
                                                             have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q162
                                                             have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q163
                                                             have q165 := HeckeWeil.Money.payRight _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q164)
                                                             have q166 := HeckeWeil.Money.payRight _ _ _ q156 _ (@HeckeWeil.Money.payLeft 20480000 q54 _ q106 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q53 _
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                                             have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q160 q165) (HeckeWeil.Money.payLeft _ _ _ q159 _ q166) (@HeckeWeil.Money.flipEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                             have q168 := HeckeWeil.Money.stepLL _ _ _ q139 (HeckeWeil.Money.stepLL _ _ _ q151 q167)
                                                             have q169 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q64 q92) (HeckeWeil.Money.stepLL _ _ _ q127 q168)
                                                             let q170 := HeckeWeil.Money.scale 102400000 (Real.log 1) + q58
                                                             have q171 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q171
                                                             have q173 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q172
                                                             let q174 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q53
                                                             let q175 := q174 + q106
                                                             have q176 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q173)
                                                             let q177 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q170
                                                             let q178 := q177 + q175
                                                             have q179 := HeckeWeil.Money.payScale 20480000 2 (q178 + q159)
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q170 + q175 + q159) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q159 _ q176)
                                                             have q180 := HeckeWeil.Money.payLeaf 102400000 20480000 (Real.log 1)
                                                             have q181 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q180)
                                                             have q182 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q181)
                                                             have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 798720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q161
                                                             have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q183
                                                             have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q184
                                                             have q186 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q185)
                                                             have q187 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q179 q182) q186 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                             have q188 := HeckeWeil.Money.payRight _ _ _ q177 _ (@HeckeWeil.Money.payRight 20480000 _ q106 q174 q17 (@HeckeWeil.Money.payLeft 20480000 _ q18 _ q17
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q17)))
                                                             let q189 := q76 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q190 := HeckeWeil.Money.scale 0 q17
                                                             have q191 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))
                                                             have q192 := HeckeWeil.Money.payRight _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q191)
                                                             have q193 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q192)
                                                             have q194 := HeckeWeil.Money.payRight _ _ _ q174 _ (@HeckeWeil.Money.payRight 20480000 q21 _ q190 q19 (@HeckeWeil.Money.payRight 20480000 q20 _ _ q19
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q19)))
                                                             have q195 := HeckeWeil.Money.payLeft _ _ _ q189 _ (HeckeWeil.Money.payRight _ _ _ q177 _ q194)
                                                             have q196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q193) q195
                                                             have q197 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have q198 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                             have q199 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                             have q200 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                             have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ q198 (HeckeWeil.Money.NormLemma.tr _ _ _ q199 q200)
                                                             have q202 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q201
                                                             have q203 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q202
                                                             have q204 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                             have q205 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q203 q204)
                                                             have q206 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q205
                                                             have q207 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                             have q208 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q206 q207) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                             have q209 := HeckeWeil.Money.NormLemma.tr _ _ _ q208 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 1)
                                                               (@HeckeWeil.Money.NormLemma.qp_pow 199999999999999999999 0 2 39999999999999999999999999999999999999999 0 rfl))
                                                             have q210 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (2 * OfScientific.ofScientific 1 false 20) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (2 * C0) 2) q209
                                                             have q211 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) q210
                                                             have q212 := HeckeWeil.Money.NormLemma.ticomm q15 (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)
                                                             have q213 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q7 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _))
                                                             have q214 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q213
                                                             have q215 := HeckeWeil.Money.NormLemma.tr _ _ _ q214 (HeckeWeil.Money.NormLemma.ti1' q12)
                                                             have q216 := HeckeWeil.Money.NormLemma.tr _ (1 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q215
                                                             have q217 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q216 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                             have q218 := HeckeWeil.Money.NormLemma.tr _ _ _ q217 (HeckeWeil.Money.NormLemma.rpnat q12 1)
                                                             have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (1 / L u) 2) q218
                                                             have q220 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q211 q212) q219
                                                             have q225 := HeckeWeil.Money.payLeft _ _ _ q38 _ (@HeckeWeil.Money.payRight 20480000 _ _ q25 q30 (@HeckeWeil.Money.payRight 20480000 _ q31 q67 q30
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q30)))
                                                             have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q225
                                                             let q227 := q190 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 q19)
                                                             let q228 := q174 + q227
                                                             have q229 := HeckeWeil.Money.payRight _ _ _ (q177 + q228) _ q226
                                                             have q230 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000 20480000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q230
                                                             have q232 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q231
                                                             have q233 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q232)
                                                             let q234 := HeckeWeil.Money.scale 0 q30
                                                             have q235 := HeckeWeil.Money.payLeft _ _ _ (q25 + (q67 + q234) + q38 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q233
                                                             have q236 := HeckeWeil.Money.payLeft _ _ _ q38 _ (@HeckeWeil.Money.payRight 20480000 _ _ q25 q27 (@HeckeWeil.Money.payLeft 20480000 q67 q28 q234 q27
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q27)))
                                                             have q237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q236
                                                             have q238 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q170 + q228) _ q237
                                                             have q241 := HeckeWeil.Money.DB.scaleSame 39999999999999999999999999999999999999999 0 q15
                                                             have q244 := fun (q239 : 0 < q16) => have q243 := (fun (q240 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q241 q240) q239 :);
                                                               (HeckeWeil.Money.refuteLe _ _ q243 :)
                                                             have q245 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q7 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                             have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ q245 (HeckeWeil.Money.NormLemma.rpnat q7 2)
                                                             have q247 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN
                                                               (L u) 3) q246
                                                             have q248 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q247)
                                                             have q249 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 (L u ^ 3 :)) q248
                                                             have q250 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) q249
                                                             have q255 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                             have q256 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q255)
                                                             have q257 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400000 (Real.log 1) + (HeckeWeil.Money.scale 0 q5 + q57))) _ q256
                                                             let q258 := q25 + (q28 + q234)
                                                             let q259 := q258 + q38 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 20480000 _ q6 q57 q5
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q5))
                                                             have q261 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q260
                                                             have q262 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q261)
                                                             have q263 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q257) q262
                                                             have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ (HeckeWeil.Money.payLeaf 40960000 20480000 q8)
                                                             have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ q264
                                                             have q266 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q265
                                                             let q267 := q54 + q227
                                                             have q268 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q266)
                                                             have q273 := fun (q269 : 0 < q24) => have q272 := (fun (q270 : q7 ≤ 0) => have q271 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q7 1) q270 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q271 q269 :) :); (HeckeWeil.Money.refuteLe _ _ q272 :)
                                                             have q278 := fun (q274 : 0 < q26) => have q277 := (fun (q275 : q24 ≤ 0) => have q276 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q24) q275 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q276 q274 :) :); (HeckeWeil.Money.refuteLe _ _ q277 :)
                                                             have q283 := fun (q279 : 0 < q29) => have q282 := (fun (q280 : q26 ≤ 0) => have q281 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q26) q280 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q281 q279 :) :); (HeckeWeil.Money.refuteLe _ _ q282 :)
                                                             have q287 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             have q288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q35 + HeckeWeil.Money.scale 0 q36) _ q287
                                                             have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q258 _ q288)
                                                             let q290 := HeckeWeil.Money.scale 61440000 q8
                                                             let q291 := HeckeWeil.Money.scale 102400000 (Real.log 1) + (HeckeWeil.Money.scale 0 q5 + q290)
                                                             let q292 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q291 + q267
                                                             have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q35) _ (HeckeWeil.Money.payLeaf 0 20480000 q36)
                                                             have q294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q293
                                                             have q295 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q258 _ q294)
                                                             have q296 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q292 _ q289) (HeckeWeil.Money.payRight _ _ _ q292 _ q295)
                                                             have q297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q36) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q35)
                                                             have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q297
                                                             have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q258 _ q298)
                                                             let q301 := HeckeWeil.Money.scale 1 q7
                                                             let q302 := HeckeWeil.Money.scale 100 q4
                                                             let q304 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q33)
                                                             let q308 := HeckeWeil.Money.scale 0 q7
                                                             let q309 := HeckeWeil.Money.scale 100 q34 + HeckeWeil.Money.scale 100 q304
                                                             let q310 := q302 + q308 + q309
                                                             have q311 := HeckeWeil.Money.payScale 1 1 q310 (q302 + q301 + q309) q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 _ q301 q302 q7
                                                               (@HeckeWeil.Money.payLeaf 0 1 q7)))
                                                             have q312 := HeckeWeil.Money.payScale 1 100 q310 (HeckeWeil.Money.scale 200 q4 + q308 + q309) q4 (@HeckeWeil.Money.payLeft 100 _ _ q309 q4
                                                               (@HeckeWeil.Money.payLeft 100 q302 _ q308 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                                             have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q34) _ (HeckeWeil.Money.payLeaf 0 100 q304)
                                                             have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q308) _ q314
                                                             have q316 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q304) _ (HeckeWeil.Money.payLeaf 100 100 q34)
                                                             have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q308) _ q316
                                                             have q319 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q4 + q308 + (HeckeWeil.Money.scale 200 q34 + HeckeWeil.Money.scale 0 q304))
                                                             have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                                                             have q321 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q34 + HeckeWeil.Money.scale 0 q304) _ q320
                                                             have q327 := fun (q300 : q301 = q302) (q303 : q304 = q34) (q305 : 0 < q7) (q306 : q4 ≤ q304) => have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q312
                                                               (HeckeWeil.Money.weakenEq _ _ q300) :); have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q317 (HeckeWeil.Money.weakenEq _ _ q303) :);
                                                               have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q302 _ q301 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                                               (@HeckeWeil.Money.payRight 100 _ q309 _ q304 q314) q306 :); have q326 := (fun (q307 : q34 ≤ 0) => have q323 := (HeckeWeil.Money.stepLL _ _ _
                                                               (@HeckeWeil.Money.payLe 100 _ _ _ q34 _ (@HeckeWeil.Money.payRight 100 _ _ _ q34 q316) (@HeckeWeil.Money.payZero 100 _) q307) q322 :); have q324 := (HeckeWeil.Money.stepTL _ _ _
                                                               (HeckeWeil.Money.payLt _ _ _ _ _ _ q319 q321 q305) q323 :); have q325 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q313 q318) q324 :);
                                                               (HeckeWeil.Money.crash _ q325 :) :); (HeckeWeil.Money.refuteLe _ _ q326 :)
                                                             have q328 := HeckeWeil.Money.NormLemma.ticomm q33 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q329 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have q330 := HeckeWeil.Money.DB.rpPos _ q33 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have q331 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                             have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q33 q33 (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q33)))
                                                             have q333 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q331 q332) (Param.r_eq u.base)
                                                             have q334 := HeckeWeil.Money.stepTL _ _ _ q330 (HeckeWeil.Money.flipEq _ _ q333)
                                                             have q335 := HeckeWeil.Money.DB.logPosLe _ _ q334 (HeckeWeil.Money.weakenEq _ _ q333)
                                                             have q339 := HeckeWeil.Money.payLeaf 0 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1
                                                             have q340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q339
                                                             have q341 := HeckeWeil.Money.payLeft _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q340)
                                                             let q342 := HeckeWeil.Money.scale 40960000 q35
                                                             let q343 := q258 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q342 + HeckeWeil.Money.scale 0 q36))
                                                             let q344 := q343 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q345 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q291 + q267 + q344
                                                             have q346 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998136865564 6931 q345 (q292 + q344) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q344 _ q341)
                                                             have q347 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981368655640000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q347
                                                             have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q348
                                                             have q350 := HeckeWeil.Money.payLeft _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q349)
                                                             let q351 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999962740879650000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q291 + q267 + q344
                                                             have q352 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998136865564 10000 q345 q351 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q344 _ q350)
                                                             have q353 := HeckeWeil.Money.payLt _ _ _ _ _ _ q346 q352 HeckeWeil.Money.LogConst.lower
                                                             have q355 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371343370000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q355
                                                             have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q356
                                                             have q358 := HeckeWeil.Money.payLeft _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q357)
                                                             let q359 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q291 + q267 + q344
                                                             have q360 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998137134337 10000 q359 q351 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q344 _ q358)
                                                             have q361 := HeckeWeil.Money.payLeaf 0 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1
                                                             have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q361
                                                             have q363 := HeckeWeil.Money.payLeft _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q362)
                                                             let q364 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q291
                                                             let q365 := q364 + q267
                                                             have q366 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998137134337 6932 q359 (q365 + q344) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q344 _ q363)
                                                             have q367 := HeckeWeil.Money.payLt _ _ _ _ _ _ q360 q366 HeckeWeil.Money.LogConst.upper
                                                             have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 20480000 _ _ q342 q36
                                                               (HeckeWeil.Money.payLeaf 0 20480000 q36))
                                                             have q369 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q258 _ q368)
                                                             have q370 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                               (HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                             have q371 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q370
                                                             have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ q371 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                             have q373 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q372
                                                             have q374 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q373) (HeckeWeil.Money.NormLemma.rr q33)
                                                             have q375 := HeckeWeil.Money.Translate.yes _ _ q374 (Param.t_big u.base)
                                                             have q376 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q375
                                                             have q377 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ q344 q365 _ (@HeckeWeil.Money.payRight 20480000 _ _ q343 _
                                                               (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ q88))) (HeckeWeil.Money.payRight _ _ _ q365 _ q369) q376
                                                             have q378 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payRight 20480000 q21 _ q190 q19 (@HeckeWeil.Money.payRight 20480000 q20 _ _ q19
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q19)))
                                                             let q379 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q342 + HeckeWeil.Money.scale 20480000 q36)
                                                             have q380 := HeckeWeil.Money.payLeft _ _ _ (q258 + q379 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q364 _ q378)
                                                             have q381 := HeckeWeil.Money.payLeft _ _ _ q379 _ (@HeckeWeil.Money.payRight 20480000 _ _ q25 q30 (@HeckeWeil.Money.payRight 20480000 q234 q31 q28 q30
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q30)))
                                                             have q382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q381
                                                             let q383 := q190 + q21
                                                             have q384 := HeckeWeil.Money.payRight _ _ _ (q364 + (q54 + q383)) _ q382
                                                             have q387 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeaf 0 20480000 q17)
                                                             have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q13 + HeckeWeil.Money.scale 20480000 q14)) _ q387
                                                             let q389 := q32 + q379 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q390 := HeckeWeil.Money.payLeft _ _ _ q389 _ (HeckeWeil.Money.payRight _ _ _ q364 _ q388)
                                                             have q394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                               (@HeckeWeil.Money.payRight 20480000 _ q379 q32 q35 (@HeckeWeil.Money.payRight 20480000 q37 _ _ q35 (@HeckeWeil.Money.payLeft 20480000 _ q342 _ q35
                                                               (HeckeWeil.Money.payLeaf 20480000 20480000 q35))))
                                                             have q395 := HeckeWeil.Money.payRight _ _ _ (q364 + q23) _ q394
                                                             have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 20480000 _ q6 q290 q5
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q5))
                                                             have q397 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q396
                                                             let q398 := q32 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q37) + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q399 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q397)
                                                             have q403 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q304) _ (HeckeWeil.Money.payLeaf 0 1 q34)
                                                             have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q403
                                                             have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q34) _ (HeckeWeil.Money.payLeaf 1 1 q304)
                                                             have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q405
                                                             have q411 := fun (q400 : q304 = q34) (q401 : q304 ≤ q4) => have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 q406 (HeckeWeil.Money.flipEq _ _ q400) :); have q410 := (fun
                                                               (q402 : q4 < q34) => have q408 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q304 q4 q406 (@HeckeWeil.Money.payLeft 1 _ _ _ q4
                                                               (@HeckeWeil.Money.payLeaf 1 1 q4)) q401) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q404 q402) :);
                                                               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q407 q408) :) :); (HeckeWeil.Money.refuteLt _ _ q410 :)
                                                             have q412 := HeckeWeil.Money.DB.logPosLe _ _ q330 (HeckeWeil.Money.flipEq _ _ q333)
                                                             have q413 := HeckeWeil.Money.protectCut _ q411 (HeckeWeil.Money.DB.rpLog _ _ _ q328 q329) q412
                                                             have q416 := HeckeWeil.Money.payLeaf 81920000 20480000 (Real.log 1)
                                                             have q417 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ (q6 + q290) _ q416)
                                                             have q418 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q417)
                                                             let q419 := HeckeWeil.Money.scale 81920000 (Real.log 1) + (q6 + q290)
                                                             have q420 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q420
                                                             have q422 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q421
                                                             have q423 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q422)
                                                             let q424 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369577240000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q23
                                                             have q425 := HeckeWeil.Money.payScale 20480000 2
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q23 + q398) (q424 + q398) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q398 _ q423)
                                                             have q426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                               (@HeckeWeil.Money.payRight 20480000 _ q38 q32 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q37 _ q287))
                                                             have q427 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q425 (HeckeWeil.Money.payRight _ _ _ q424 _ q426)
                                                             have q428 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                             have q438 := fun (q429 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q430 : HeckeWeil.Money.scale 10000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                               (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q429 :); have q433 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                               (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
                                                               (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q430 :); have q437 := (fun (q431 : HeckeWeil.Money.scale 4 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q435 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                               (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q434 q431 :); have q436 := (HeckeWeil.Money.stepTT _ _ _ q432 (HeckeWeil.Money.stepTT _ _ _ q433 q435) :);
                                                               (HeckeWeil.Money.crash _ q436 :) :); (HeckeWeil.Money.refuteLt _ _ q437 :)
                                                             have q439 := HeckeWeil.Money.protectCut _ q438 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                             have q440 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                               (HeckeWeil.Money.Bridge.dyadic _ _ _ q428 2) HeckeWeil.Money.DB.onePos q439
                                                             have q441 := HeckeWeil.Money.payLeaf 409600000 389120000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q441
                                                             have q443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q442
                                                             have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q443
                                                             have q445 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q444)
                                                             let q446 := q424 + q40
                                                             have q447 := HeckeWeil.Money.payScale 95000 4096 q446 (q424 + (q39 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) q445
                                                             have q448 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369577240000 1807090000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q449 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q448
                                                             have q450 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q449
                                                             have q451 := HeckeWeil.Money.payLeft _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q450)
                                                             have q452 := HeckeWeil.Money.payScale 95000 19022 q446
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q23 + q40) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q40 _ q451)
                                                             have q453 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                             have q454 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q427 q440) (HeckeWeil.Money.payLe _ _ _ _ _ _ q447 q452 q453)
                                                             have q458 := fun (q1 : (¬len (Blocks.mask b I) * (2 * C0) ^ 2 ≤ (1 / L u) ^ 2 :)) => have q221 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q220 q1) :);
                                                               have q222 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q12 1) q221 :); have q223 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q222) :);
                                                               have q224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q188) q196 q223 :); have q251 := (HeckeWeil.Money.stepTL _ _ _
                                                               (HeckeWeil.Money.protectCut _ q244 q222) (HeckeWeil.Money.Translate.yes _ _ q250 tail) :); have q252 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q251) :);
                                                               have q253 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q235 q238) q252 :); have q254 := (HeckeWeil.Money.stepLL _ _ _ q187
                                                               (HeckeWeil.Money.stepLL _ _ _ q224 q253) :); have q284 := (HeckeWeil.Money.protectCut _ q278 (HeckeWeil.Money.protectCut _ q283 q251) :);
                                                               have q285 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q273 q284) :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q263 q268
                                                               (HeckeWeil.Money.flipEq _ _ q285) :); have q336 := (HeckeWeil.Money.protectCut _ q327 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.rpLog _ _ _ q328 q329)
                                                               (HeckeWeil.Money.protectCut _ q273 q284) q335 :); have q337 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q336) :);
                                                               have q338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 (HeckeWeil.Money.payRight _ _ _ q292 _ q299) q337 :); have q354 := (HeckeWeil.Money.stepLT _ _ _ q286
                                                               (HeckeWeil.Money.stepLT _ _ _ q338 q353) :); have q385 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q244 q222)
                                                               (HeckeWeil.Money.Translate.yes _ _ q250 tail) :); have q386 := (HeckeWeil.Money.stepLL _ _ _ q377 (HeckeWeil.Money.payLe _ _ _ _ _ _ q380 q384 q385) :);
                                                               have q391 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q7) (HeckeWeil.Money.protectCut _ q273 q284) :); have q392 := (HeckeWeil.Money.DB.logPosLt _ _
                                                               (HeckeWeil.Money.DB.evenPos _ 2 q391) q221 :); have q393 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ q14
                                                               (@HeckeWeil.Money.payRight 20480000 _ _ q364 q14 (@HeckeWeil.Money.payLeft 20480000 _ q54 q383 q14 q48))) q390 q392 :); have q414 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                               (HeckeWeil.Money.Bridge.right q34) _ _ _ (HeckeWeil.Money.Bridge.right q4) q336 q413 :); have q415 := (HeckeWeil.Money.stepTL _ _ _ q393
                                                               (HeckeWeil.Money.payLe _ _ _ _ _ _ q395 q399 q414) :); have q455 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q367 q386)
                                                               (HeckeWeil.Money.stepTL _ _ _ q415 q454) :); have q456 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q254 q354) q455 :);
                                                               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q169 q456) :)
                                                             exact Classical.byContradiction q458))
  rw [b.len_mask, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [b.restr_flag, restr_anchor, dist_anchor, mul_pow, Real.sq_sqrt rate_nonneg,
    rate_F, total_Iic]
  have he := ledge_bounds N i
  split
  · refine mul_le_mul_of_nonneg_left ?_ (len_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)) _
  · rename_i hi
    rw [not_not.mp hi, ledge]
    simp

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
