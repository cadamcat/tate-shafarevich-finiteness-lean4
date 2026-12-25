-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Ledge

/-!
# The floor affects few jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Workshop

open OAI.NumberTheory.RankCircuits EC NSA Param OAI.NumberTheory.HeckeWeil.AR Op

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ} (W : Workshop D s)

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
   have q3 := @congrArg _ Prop _ _ (fun (_a : Obj.El (Arr D.S (fixed (Option (Fin N))))) => rank (K := (ActData.script D).K) (G := Gate) (blocks _a {i : Option (Fin N) | i ≠ none}) ≤ q2) (@bins.eq_1 E u D s W _ qi1)
   let q4 := D.n
   let q5 := j u q4 s none
   let q6 := HFin q5
   let q7 := k u q4 s
   let q8 := ledgeBins N q5 q7
   have q9 := @inflate_blocks q6 (instHIdxHFin q5) ((ActData.script D).K) Gate ((ActData.script D).field) Gate.instGroup (Option (Fin N)) q8 ({i | i ≠ none}) ((ActData.script D).S) D.idx (fl W)
   have q10 := @congrArg _ Prop _ _ (fun _a => rank _a ≤ q2) (Eq.symm q9)
   have q11 := @rank_inflate _ q6 ((ActData.script D).K) Gate ((ActData.script D).field) (fl W) Gate.instGroup _ (instHIdxHFin q5) (Spectator.ne D.toSpectator) (blocks q8 {i | i ≠ none})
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
   have q21 := @rawRank_mask q6 ((ActData.script D).K) Gate ((ActData.script D).field) Gate.instGroup (instHIdxHFin q5) q20
   have q22 := @congrArg _ Prop _ _ (fun _a => hnatCast _a / q15 ≤ std q2) q21
   have q26 := j_sized u (Spectator.large D.toSpectator) (@pos E u D s W) none
   let q27 : (Hy ℝ) := hnatCast q4
   let q28 := std (jScale u s none)
   let q31 := fixed ℝ
   have q43 := k_sized u (Spectator.large D.toSpectator) (@pos E u D s W)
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
   let q113 := Real.log (Nat.cast (R := ℝ) (r u))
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
   let q210 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast (R := ℝ) u.t
   let q212 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ Nat.cast (R := ℝ) u.t)
   let q215 := HeckeWeil.Money.scale 1 q114
   let q217 := HeckeWeil.Money.scale 100 q210 + HeckeWeil.Money.scale 100 q212
   let q218 := HeckeWeil.Money.scale 0 q113 + q215 + q217
   have q219 := HeckeWeil.Money.payScale 1 100 q218 (HeckeWeil.Money.scale 100 q113 + q215 + q217) q113 (@HeckeWeil.Money.payLeft 100 _ _ _ q113 (@HeckeWeil.Money.payLeft 100 _ _ q215 q113 (@HeckeWeil.Money.payLeaf 0 100 q113)))
   have q220 := HeckeWeil.Money.payScale 1 1 q218 (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114 + q217) q114 (@HeckeWeil.Money.payLeft 1 _ _ q217 q114 (@HeckeWeil.Money.payRight 1 q215 _ _ q114
     (@HeckeWeil.Money.payLeaf 1 1 q114)))
   have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q212) _ (HeckeWeil.Money.payLeaf 0 100 q210)
   have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114) _ q222
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q210) _ (HeckeWeil.Money.payLeaf 100 100 q212)
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q113 + HeckeWeil.Money.scale 2 q114) _ q224
   have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q113) _ (HeckeWeil.Money.payLeaf 1 1 q114)
   have q229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q210 + HeckeWeil.Money.scale 100 q212) _ q228
   have q230 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q113 + q215 + (HeckeWeil.Money.scale 0 q210 + HeckeWeil.Money.scale 100 q212))
   have q234 := fun (q209 : 0 < q210) (q211 : q212 ≤ q113) (q213 : q212 = q210) (q214 : q215 = HeckeWeil.Money.scale 100 q113) => have q221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q219 q220 (HeckeWeil.Money.flipEq _ _ q214) :);
     have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q223 q225 (HeckeWeil.Money.flipEq _ _ q213) :); have q227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225 (@HeckeWeil.Money.payLeft 100 _ _ _ q113 (@HeckeWeil.Money.payLeft 100 _ _ _ q113
     (@HeckeWeil.Money.payLeaf 0 100 q113))) q211 :); have q233 := (fun (q216 : q114 < 0) => have q231 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q229 q230 q216) (@HeckeWeil.Money.payLt 99 _ _ _ _ q210
     (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q217 _ q210 q222) q209) :); have q232 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q221 q226) (HeckeWeil.Money.stepLT _ _ _ q227 q231) :);
     (HeckeWeil.Money.crash _ q232 :) :); (HeckeWeil.Money.refuteLt _ _ q233 :)
   have q243 := fun (q235 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q236 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q238 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q235 :); have q239 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q236 :); have q242 := (fun (q237 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q240 := (HeckeWeil.Money.stepTL _ _ _ q239 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q237) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q238 q240) :) :);
     (HeckeWeil.Money.refuteLe _ _ q242 :)
   have q244 := HeckeWeil.Money.protectCut _ q243 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q245 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q247 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q246
   have q248 := HeckeWeil.Money.NormLemma.tr _ _ _ q247 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q249 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q248
   have q250 := HeckeWeil.Money.NormLemma.rr (Nat.cast (R := ℝ) u.t)
   have q251 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q249) q250
   have q252 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q251 (t_big u))
   have q253 := HeckeWeil.Money.DB.rpPos _ (Nat.cast (R := ℝ) u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q254 := HeckeWeil.Money.NormLemma.rr (Nat.cast (R := ℝ) (r u))
   have q255 := HeckeWeil.Money.Translate.rpowN (Nat.cast (R := ℝ) 2) u.t
   have q256 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q250
   have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) (HeckeWeil.Money.NormLemma.tr _ _ _ q255 q256)
   have q258 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q254 q257) (r_eq u)
   have q259 := HeckeWeil.Money.DB.logPosLe _ _ q253 (HeckeWeil.Money.flipEq _ _ q258)
   have q260 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast (R := ℝ) u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q261 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q262 := HeckeWeil.Money.protectCut _ q234 (HeckeWeil.Money.DB.mulPP _ _ q244 q252) q259 (HeckeWeil.Money.DB.rpLog _ _ _ q260 q261) (HeckeWeil.Money.DB.mulScale 99 0 q113)
   have q263 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q114 1) q262
   have q264 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q115) q263
   have q265 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 1 0 q116) q264
   have q266 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q113) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q267 := HeckeWeil.Money.NormLemma.ticomm q113 (HeckeWeil.Money.NormLemma.qp 99 0)
   have q268 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q266 q267) (HeckeWeil.Money.NormLemma.qp_nat 2)
   have q269 := HeckeWeil.Money.NormLemma.tr _ _ _ q268 (HeckeWeil.Money.NormLemma.rpnat q114 2)
   have q270 := HeckeWeil.Money.NormLemma.tr _ ((q113 * 100) ^ Nat.cast (R := ℝ) 3 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 3) q269
   have q271 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q270)
   have q272 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 (L u ^ 3 :)) q271
   let q284 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q195
   have q295 := HeckeWeil.Money.NormLemma.tr _ ((q113 * 100) ^ Nat.cast (R := ℝ) 2 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) (@HeckeWeil.Money.NormLemma.tr _ _ q144 (@HeckeWeil.Money.NormLemma.co₂ _ _ q114 _ _
     (HeckeWeil.Money.NormLemma.tr _ _ _ q266 q267) (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q114 1))
   have q296 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q295
   have q297 := HeckeWeil.Money.NormLemma.tr _ _ _ q296 (HeckeWeil.Money.NormLemma.ticomm s q144)
   have q327 := fun (q322 : 0 < q144) (q323 : 0 ≤ q114) => have q326 := (fun (q324 : q114 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q323 q324) q322 :); (HeckeWeil.Money.refuteLe _ _ q326 :)
   have q350 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q369 := HeckeWeil.Money.NormLemma.tr _ ((q113 * 100) ^ Nat.cast (R := ℝ) 5 :) _ (HeckeWeil.Money.Translate.rpowN (L u) 5) (@HeckeWeil.Money.NormLemma.tr _ _ q137 (@HeckeWeil.Money.NormLemma.co₂ _ _ q114 _ _
     (HeckeWeil.Money.NormLemma.tr _ _ _ q266 q267) (@HeckeWeil.Money.NormLemma.qp_nat 4)) (@HeckeWeil.Money.NormLemma.rpnat q114 4))
   have q370 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q369
   have q371 := HeckeWeil.Money.NormLemma.tr _ _ _ q370 (HeckeWeil.Money.NormLemma.ticomm s q137)
   have q397 := fun (q23 : ShelfModel.Stage) => have q395 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q23 q4 q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q24 (@Transfer.Prog.models_empty q23) q25 :);
     have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q27 _ (fun i => Nat.cast (R := ℝ) (q24 i))
     (@Transfer.Prog.models_empty q23) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q28 _ (fun i => jScale u s none) q32 (@Transfer.tr_std q23 ℝ (jScale u s none)) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
     (@instMulHy._proof_1 ℝ Real.instMul q27 q28) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (q27 * q28) _ (fun i => Nat.cast (R := ℝ) (q24 i) * jScale u s none) (@Transfer.Prog.models_empty q23) q34 :);
     have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (jScale u s none)) _ q29 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => upDy (Nat.cast (R := ℝ) (q24 i) * jScale u s none))
     (@Transfer.Prog.models_empty q23) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hnatCast q5) _ (fun i => Nat.cast
     (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 i) * jScale u s none))) q35 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q393 := (fun (q41 : Reidx q23) (q42 : ∀ (i : ShelfModel.Sample), Nat.cast
     (R := ℝ) (q24 (q41.run i)) * jScale u s none ≤ Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 (q41.run i)) * jScale u s none))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q24 (q41.run i))
     (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q25 q41) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q44) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => upDy
     (Nat.cast (R := ℝ) (q24 (q41.run i)) * q44)) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q47 :); have q49 := (Transfer.Prog.models_push _
     (fun ρ => ℝ) q31 _ (hnatCast q7) _ (fun i => Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24 (q41.run i)) * q44))) (@Transfer.Prog.models_empty q41.stage) q48 :); have q51 := (@Transfer.tr_std q41.stage ℝ (Nat.cast (R := ℝ) 2) :);
     have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 2 _ (fun i => Nat.cast (R := ℝ) 2) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q27
     (std q44)) _ (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q31 _ q27 _ _ (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q31
     (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q45)) (@Transfer.tr_std _ ℝ q44)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q50 _ (fun i => Nat.cast (R := ℝ) (q24 (q41.run i)) * q44) q52 q53 :);
     have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q50) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (2 * q50) _ (fun i => Nat.cast (R := ℝ) 2 * (Nat.cast (R := ℝ) (q24
     (q41.run i)) * q44)) q49 q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :); have q391 := (fun (q58 : Reidx q41.stage) (q59 : ∀ (i : ShelfModel.Sample), Nat.cast (R := ℝ) (upDy (Nat.cast (R := ℝ) (q24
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
     have q389 : (∀ (q98 : ShelfModel.Sample), Nat.cast (R := ℝ) (Nat.card { i : Fin (upDy (Nat.cast (R := ℝ) (q24 (q41.run (q58.run q98))) * jScale u s none)) // ledgeBin N (upDy (Nat.cast (R := ℝ) (q24 (q41.run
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
     have q273 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q132 (@HeckeWeil.Money.Translate.rdiv _ q112) (@HeckeWeil.Money.NormLemma.ticomm q131 q121)) q272 :);
     let q278 := (q201 + HeckeWeil.Money.scale 2 q134 :); let q279 := (q278 + q187 :); have q280 := (HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payRight 1 _ q152 q191 q151 (@HeckeWeil.Money.payRight 1 _ _ q149 q151
     (@HeckeWeil.Money.payLeaf 0 1 q151))) :); let q281 := (q149 + HeckeWeil.Money.scale 0 q151 :); have q282 := (HeckeWeil.Money.payLeft _ _ _ (q279 + (q191 + q281)) _ (@HeckeWeil.Money.payLeft 1 q196 _ q206 _
     (@HeckeWeil.Money.payLeft 1 _ _ q195 _ (@HeckeWeil.Money.payLeaf 1 1 _))) :); have q283 := (HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payRight 1 q281 _ q191 _ (@HeckeWeil.Money.payLeft 1 q149 _ _ _
     (@HeckeWeil.Money.payLeaf 1 1 _))) :); let q285 := (q284 + q206 :); have q286 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q282 (HeckeWeil.Money.payRight _ _ _ q285 _ q283) :); have q292 := (fun (q287 : 0 < q132) (q288 : 0 ≤ q121) =>
     have q291 := (fun (q289 : q131 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q288 q289) q287 :); (HeckeWeil.Money.refuteLe _ _ q291 :) :); have q293 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q112)
     (@HeckeWeil.Money.Translate.nn _ q112 (@HeckeWeil.Money.NormLemma.rr q112)) :); have q298 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q99) q297 :); have q299 := (HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.ticomm q99 _) (@HeckeWeil.Money.NormLemma.tr _ _ q148 (@HeckeWeil.Money.NormLemma.tiass q144 s q99) (@HeckeWeil.Money.NormLemma.co₂ _ q144 q144 _ q139 (@HeckeWeil.Money.NormLemma.rr q144)
     (@HeckeWeil.Money.NormLemma.ticomm s q99))) :); have q300 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q298 q299) :);
     have q301 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q131) q300 :); have q305 := (HeckeWeil.Money.payLeft _ _ _ q281 _ (@HeckeWeil.Money.payRight 1 _ q146 q143 q145 (@HeckeWeil.Money.payLeaf 0 1 q145)) :);
     have q306 := (HeckeWeil.Money.payRight _ _ _ q285 _ (HeckeWeil.Money.payRight _ _ _ q279 _ q305) :); let q307 := (q147 + q281 :); have q308 := (HeckeWeil.Money.payLeft _ _ _ q307 _ (@HeckeWeil.Money.payRight 1 q187 _ q278 _
     (@HeckeWeil.Money.payRight 1 q140 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) :); have q309 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q306 (HeckeWeil.Money.payRight _ _ _ q285 _ q308) :); have q314 := (fun (q310 : 0 < q150) =>
     have q313 := (fun (q311 : q148 ≤ 0) => have q312 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q148) q311 :); (HeckeWeil.Money.absurdLe _ _ q312 q310 :) :); (HeckeWeil.Money.refuteLe _ _ q313 :) :);
     have q317 := (HeckeWeil.Money.payRight _ _ _ q278 _ (@HeckeWeil.Money.payLeft 1 _ _ q140 q138 (@HeckeWeil.Money.payLeaf 1 1 q138)) :); have q318 := (HeckeWeil.Money.payRight _ _ _ q285 _ (HeckeWeil.Money.payLeft _ _ _ q307 _ q317) :);
     have q319 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q318 (HeckeWeil.Money.payRight _ _ _ q285 _ q308) :); let q320 := (q278 + q141 :); have q321 := (HeckeWeil.Money.payRight _ _ _ q320 _ (@HeckeWeil.Money.payLeft 1 q147 _ q281 q142
     (@HeckeWeil.Money.payLeft 1 q143 _ q146 q142 (@HeckeWeil.Money.payLeaf 1 1 q142))) :); have q333 := (fun (q328 : 0 < q148) (q329 : 0 ≤ q139) => have q332 := (fun (q330 : q144 ≤ 0) => HeckeWeil.Money.absurdLe _ _
     (HeckeWeil.Money.DB.mulBN _ _ q330 q329) q328 :); (HeckeWeil.Money.refuteLe _ _ q332 :) :); have q334 := (HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q99) :); have q335 := (HeckeWeil.Money.DB.mulNN _ _ q334
     (HeckeWeil.Money.relax _ _ (@pos E u D s W)) :); have q343 := (fun (q338 : 0 < q148) (q339 : 0 ≤ q144) => have q342 := (fun (q340 : q139 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q339 q340) q338 :);
     (HeckeWeil.Money.refuteLe _ _ q342 :) :); let q348 := (HeckeWeil.Money.scale 2 q142 + q146 + q281 :); let q349 := (q320 + q348 :); have q351 := (HeckeWeil.Money.payLeft _ _ _ (q118 + q120 + q205) _
     (HeckeWeil.Money.payLeft _ _ _ q195 _ q350) :); have q352 := (HeckeWeil.Money.payRight _ _ _ q284 _ (@HeckeWeil.Money.payLeft 1 _ q170 q205 q117 (@HeckeWeil.Money.payLeft 1 q118 _ q120 q117 (@HeckeWeil.Money.payLeaf 1 1 q117))) :);
     have q353 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q351) (HeckeWeil.Money.payLeft _ _ _ q349 _ q352) :); have q354 := (HeckeWeil.Money.payRight _ _ _ q196 _ (@HeckeWeil.Money.payLeft 1 _ _ q205 q119
     (@HeckeWeil.Money.payRight 1 q120 _ q118 q119 (@HeckeWeil.Money.payLeaf 1 1 q119))) :); have q357 := (HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payRight 1 q135 _ q201 q134 (@HeckeWeil.Money.payLeaf 1 1 q134)) :);
     let q358 := (q196 + (q118 + HeckeWeil.Money.scale 2 q119 + q205) :); have q359 := (HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q357) :); let q360 := (q202 + q141 :);
     have q361 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q142 + q146) _ (@HeckeWeil.Money.payRight 1 _ _ q149 q151 (@HeckeWeil.Money.payLeaf 0 1 q151)) :); have q362 := (HeckeWeil.Money.payRight _ _ _ q358 _
     (HeckeWeil.Money.payRight _ _ _ q360 _ q361) :); have q365 := (HeckeWeil.Money.payRight _ _ _ q360 _ (@HeckeWeil.Money.payLeft 1 q147 _ q152 q142 (@HeckeWeil.Money.payLeft 1 q143 _ q146 q142 (@HeckeWeil.Money.payLeaf 1 1 q142))) :);
     let q366 := (q360 + q153 :); have q367 := (HeckeWeil.Money.payRight _ _ _ (q118 + HeckeWeil.Money.scale 2 q119) _ (@HeckeWeil.Money.payRight 1 q178 _ q123 q124 (HeckeWeil.Money.payLeaf 0 1 q124)) :);
     have q368 := (HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payRight _ _ _ q196 _ q367) :); have q372 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q99) q371 :);
     have q373 := (HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q99 _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q137 s q99) (@HeckeWeil.Money.NormLemma.co₂ _ q137 q137 _ q139
     (@HeckeWeil.Money.NormLemma.rr q137) (@HeckeWeil.Money.NormLemma.ticomm s q99))) :); have q374 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q372 q373) (HeckeWeil.Money.NormLemma.rr q112) :);
     have q375 := (@congrArg _ Prop _ _ (fun _a => q99 * _a ≤ Nat.cast (R := ℝ) (upDy (q99 * _a))) (jScale.eq_1 u s) :); have q376 := (HeckeWeil.Money.Translate.yes _ _ q374 (Eq.mp q375 (q42 (q58.run q98))) :);
     have q379 := (HeckeWeil.Money.payLeft _ _ _ (q123 + HeckeWeil.Money.scale 1 q124) _ (@HeckeWeil.Money.payRight 1 q120 _ q118 q119 (@HeckeWeil.Money.payLeaf 1 1 q119)) :); have q380 := (HeckeWeil.Money.payLeft _ _ _ q366 _
     (HeckeWeil.Money.payRight _ _ _ q196 _ q379) :); have q381 := (HeckeWeil.Money.payLeft _ _ _ q141 _ (@HeckeWeil.Money.payLeft 1 q201 _ q135 q133 (@HeckeWeil.Money.payLeaf 0 1 q133)) :); have q382 := (HeckeWeil.Money.payRight _ _ _
     (q196 + q125) _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q381) :); have q387 := (fun (q111 : ¬Nat.cast (R := ℝ) q100 / q112 ≤ q2) => have q274 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q273 q111) :);
     have q275 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q265 q274) :); have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q197 _ q200) q208 (HeckeWeil.Money.weakenEq _ _ q275) :);
     have q277 := (HeckeWeil.Money.stepLL _ _ _ q186 (HeckeWeil.Money.stepLL _ _ _ q199 q276) :); have q294 := (HeckeWeil.Money.protectCut _ q292 (HeckeWeil.Money.stepLT _ _ _ q265 q274) q293 :);
     have q302 := (HeckeWeil.Money.stepTL _ _ _ q294 (HeckeWeil.Money.Translate.yes _ _ q301 (q59 q98)) :); have q303 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q302) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q207 _ q280) q286 q303 :); have q315 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q314 q302) :); have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q285 _ q283) q309 (HeckeWeil.Money.weakenEq _ _ q315) :); have q336 := (HeckeWeil.Money.protectCut _ q333 (HeckeWeil.Money.protectCut _ q314 q302) q335 :); have q337 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.oddSame q114 2) (HeckeWeil.Money.protectCut _ q327 q336 q262) :); have q344 := (HeckeWeil.Money.protectCut _ q343 (HeckeWeil.Money.protectCut _ q314 q302) (HeckeWeil.Money.DB.evenNN q114 1) :);
     have q345 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q337 q344) :); have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q319 (HeckeWeil.Money.payRight _ _ _ q285 _ q321) (HeckeWeil.Money.flipEq _ _ q345) :);
     have q347 := (HeckeWeil.Money.stepLL _ _ _ q304 (HeckeWeil.Money.stepLL _ _ _ q316 q346) :); have q355 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q116 _ (HeckeWeil.Money.DB.scaleSame 1 0 q116)
     (@HeckeWeil.Money.DB.Same.pos q115 q116 (HeckeWeil.Money.DB.invSame q115) (@HeckeWeil.Money.DB.Same.pos q114 q115 (HeckeWeil.Money.DB.oddSame q114 1) (HeckeWeil.Money.protectCut _ q327 q336 q262)))) :);
     have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q353 (HeckeWeil.Money.payLeft _ _ _ q349 _ q354) (HeckeWeil.Money.flipEq _ _ q355) :); have q363 := (HeckeWeil.Money.DB.logPosLe _ _ q294 (HeckeWeil.Money.Translate.yes _ _ q301
     (q59 q98)) :); have q364 := (HeckeWeil.Money.stepLL _ _ _ q356 (HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q362 q363) :); have q377 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.mulPP _ _ q337 q344) q376 :);
     have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q358 _ q365) q368 q377 :); have q383 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q116 _ (HeckeWeil.Money.DB.scaleSame 1 0 q116)
     (@HeckeWeil.Money.DB.Same.pos q115 q116 (HeckeWeil.Money.DB.invSame q115) (@HeckeWeil.Money.DB.Same.pos q114 q115 (HeckeWeil.Money.DB.oddSame q114 1) (HeckeWeil.Money.protectCut _ q327 q336 q262)))) q274 :);
     have q384 := (HeckeWeil.Money.stepLT _ _ _ q378 (HeckeWeil.Money.payLt _ _ _ _ _ _ q380 q382 q383) :); have q385 := (HeckeWeil.Money.stepLT _ _ _ q347 (HeckeWeil.Money.stepLT _ _ _ q364 q384) :);
     have q386 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q177 q277) q385 :); (HeckeWeil.Money.crash _ q386 :) :); have q388 := (Eq.mpr (id q110) (Classical.byContradiction q387) :); (Eq.mpr (id q101)
     (LE.le.trans q109 q388) :) :); (Transfer.doneBase q58.stage _ (Transfer.finish _ _ q97 q389) :) :); (Transfer.dischargeProof _ _ _ (Sized.upper q43) _ q57 q391 :) :); (Transfer.dischargeProof _ _ _ (Sized.lower q26) _ q40 q393 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q395 :)
   have q398 := @id (hnatCast (rawRank (K := (ActData.script D).K) (G := Gate) (blocks q8 {i : Option (Fin N) | i ≠ none})) / q15 ≤ std q2) (Eq.mpr (id q22) (Transfer.doneClose _ _ q397))
   have q399 := Iff.mpr (@HasSt.le _ _ _ (@instIsStrictOrderedRingHy ℝ _ _ Real.instIsStrictOrderedRing) _ _ _ _ q2 (@rank_hasSt q6 _ _ _ _ _ _) (@HasSt.of_std q2)) (@Growth.AlmostLE.of_le _ _ _ q13 2 _ _ q398)
   exact Eq.mpr (id q3) (Eq.mpr (id q10) (Eq.mpr q12 q399)))

variable [FlagTheory.{1}] {S : Square D.script} (t : Tape S) [t.Register]

lemma dist_shelf (N : ℕ) [NeZero N] :
    dist (W.shelf t N) (anchor (-C0)) ≤ 1 / u.L := by
  classical
  let b := t.blocks (W.bins N)
  let I := {i : Option (Fin N) | i ≠ none}
  have tail : len (b.mask I) ≤ 2 / u.L ^ 3 := by
    unfold b
    rw [ t.blocks_mask, t.len_act_range (rat_blocks ..) (pure_blocks ..)]
    exact W.tail_rank N
  apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Real.log (Nat.cast (r u))
                              let q3 := HeckeWeil.Money.NormLemma.qp 99 0 * q2
                              let q4 := HeckeWeil.Money.scale 1 q3
                              let q5 := HeckeWeil.Money.scale (nat_lit 100) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ)
                                (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                              let q6 := HeckeWeil.Money.scale 0 q2 + q4 + q5
                              have q7 := HeckeWeil.Money.payScale 1 100 q6 (HeckeWeil.Money.scale 100 q2 + q4 + q5) q2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _)))
                              have q8 := HeckeWeil.Money.payScale 1 1 q6 (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3 + q5) q3 (@HeckeWeil.Money.payLeft 1 _ _ q5 q3 (@HeckeWeil.Money.payRight 1 q4 _ _ q3
                                (@HeckeWeil.Money.payLeaf 1 1 q3)))
                              have q9 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q2)
                              have q10 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                              have q11 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q10 q11)
                              have q13 := HeckeWeil.Money.payLeaf 0 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                              have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q13
                              have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q14
                              have q16 := HeckeWeil.Money.payLeaf 100 100 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                              have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ q16
                              have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2 + HeckeWeil.Money.scale 2 q3) _ q17
                              have q19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q7 q8 q9) (HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q18 q12)
                              have q24 := fun (q20 : q3⁻¹ < 0) => have q23 := (fun (q21 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q3 _ (@HeckeWeil.Money.DB.invSame q3) q21) q20 :);
                                (HeckeWeil.Money.refuteLe _ _ q23 :)
                              have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 99)
                              have q26 := HeckeWeil.Money.NormLemma.ticomm q2 (HeckeWeil.Money.NormLemma.qp 99 0)
                              have q27 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q25 q26)
                              have q28 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q27
                              have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q30 := HeckeWeil.Money.NormLemma.tr _ (1 * (q2 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q29
                              have q31 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q30
                              have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                              have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 200) (Real.log
                                (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ q33
                              have q35 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 0) q2 + q4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 200) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                              have q37 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                              have q38 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                              have q39 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q38
                              have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q39
                              have q41 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q40
                              have q42 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q41 (r_eq u))
                              have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ q17) (@HeckeWeil.Money.payLeft 100 _ _ _ q2 (@HeckeWeil.Money.payLeft 100 _ _ q4 q2 (@HeckeWeil.Money.payLeaf 0 100 q2)))
                                (HeckeWeil.Money.DB.logPosLe _ _ q37 q42)
                              have q52 := fun (q44 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q45 : HeckeWeil.Money.scale 10000 (Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q47 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q44 :);
                                have q48 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q45 :); have q51 := (fun (q46 : Real.log
                                (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q49 := (HeckeWeil.Money.stepTL _ _ _ q48 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q46) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q47 q49) :) :); (HeckeWeil.Money.refuteLe _ _ q51 :)
                              have q53 := HeckeWeil.Money.protectCut _ q52 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                              have q54 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                              have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                              have q56 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q55
                              have q57 := HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@HeckeWeil.Money.NormLemma.ti1' _)
                              have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q57
                              have q59 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q58) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                              have q60 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q59 (t_big u))
                              have q61 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale (nat_lit 100) q2 + q4 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 100) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                              have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q2 + q4) _ q14
                              have q63 := HeckeWeil.Money.payLt _ _ _ _ _ _ q61 q62 (HeckeWeil.Money.DB.mulPP _ _ q53 q60)
                              have q66 := fun (q1 : ¬0 ≤ 1 / L u) => have q32 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q31 q1) :); have q36 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q34 q35
                                (HeckeWeil.Money.protectCut _ q24 q32) :); have q64 := (HeckeWeil.Money.stepTT _ _ _ q36 (HeckeWeil.Money.stepLT _ _ _ q43 q63) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q19 q64) :)
                              exact Classical.byContradiction q66))
  change dist (b.flag _) _ ^ 2 ≤ _
  rw [(b.fits_flag _).dist_sq (b.fits_anchor _)]
  refine le_trans (b := len (b.mask I) * (2 * C0)^2) ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 qi2
                                                             have q2 := @Tape.fullR (ActData.script D) S t
                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q4 := Real.log (Nat.cast (r u))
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
                                                             let q12 := HeckeWeil.Money.scale 40960000 (Real.log q7⁻¹)
                                                             let q13 := Real.log (q7⁻¹ ^ 2)
                                                             let q14 := len (Blocks.mask (Tape.blocks t (bins W N)) {i | i ≠ none})
                                                             let q15 := HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0 * q14
                                                             let q16 := Real.log q15
                                                             let q17 := HeckeWeil.Money.scale 20480000 q16
                                                             let q18 := Real.log q14
                                                             let q19 := HeckeWeil.Money.scale 20480000 q18
                                                             let q20 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + q19
                                                             let q21 := q17 + q20
                                                             let q22 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q12 + HeckeWeil.Money.scale 20480000 q13) + q21
                                                             let q23 := q7 ^ 3
                                                             let q24 := HeckeWeil.Money.scale 20480000 (Real.log q23)
                                                             let q25 := q23⁻¹
                                                             let q26 := Real.log q25
                                                             let q27 := HeckeWeil.Money.scale 20480000 q26
                                                             let q28 := HeckeWeil.Money.NormLemma.qp 1 0 * q25
                                                             let q29 := Real.log q28
                                                             let q30 := HeckeWeil.Money.scale 20480000 q29
                                                             let q31 := q24 + (q27 + q30)
                                                             let q32 : ℝ := Nat.cast u.t
                                                             let q33 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q32
                                                             let q34 := HeckeWeil.Money.scale 20480000 (Real.log q33) + HeckeWeil.Money.scale 20480000 (Real.log q32)
                                                             let q35 := HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q34
                                                             let q36 := q31 + q35
                                                             let q37 := q36 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q38 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q11)
                                                             have q39 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log q7⁻¹)
                                                             have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q13) _ q39
                                                             have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q40
                                                             let q42 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + (q6 + HeckeWeil.Money.scale 102400000 q8))
                                                             have q43 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q41)
                                                             have q44 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q38) (HeckeWeil.Money.payLeft _ _ _ q37 _ q43) (@HeckeWeil.Money.flipEq _ _ (@Real.log_inv q7))
                                                             have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 20480000 _ _ q12 q13
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q13))
                                                             have q46 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q45)
                                                             have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 20480000 2 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q43)) (HeckeWeil.Money.payLeft _ _ _ q37 _ q46)
                                                               (@HeckeWeil.Money.flipEq q13 _ (@HeckeWeil.Money.DB.powLog _ 2))
                                                             have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 61440000 _ _ q6 q8
                                                               (@HeckeWeil.Money.payLeaf 40960000 61440000 q8))
                                                             have q49 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q48
                                                             let q50 := q12 + HeckeWeil.Money.scale 40960000 q13
                                                             let q51 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q50
                                                             let q52 := q51 + q21
                                                             have q53 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q49)
                                                             let q54 := HeckeWeil.Money.scale 40960000 q8
                                                             let q55 := q6 + q54
                                                             let q56 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q55
                                                             let q57 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56 + q52
                                                             have q58 := HeckeWeil.Money.payScale 20480000 3 (q57 + q37) (q42 + q52 + q37) q8 q53
                                                             have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 20480000 q31 _ q35 _
                                                               (@HeckeWeil.Money.payLeft 20480000 q24 _ _ _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                                             have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ q58 (HeckeWeil.Money.payRight _ _ _ q57 _ q59) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.powLog q7 3))
                                                             have q61 := HeckeWeil.Money.stepLL _ _ _ q44 (HeckeWeil.Money.stepLL _ _ _ q47 q60)
                                                             have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log q23)) _ (@HeckeWeil.Money.payLeft 20480000 _ q27 q30 q26
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q26))
                                                             have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q62)
                                                             let q64 := HeckeWeil.Money.scale 0 q26
                                                             have q65 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log q23)
                                                             have q66 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ (q64 + q30) _ q65)
                                                             have q67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q66
                                                             have q68 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q57 _ q67)
                                                             have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q57 _ q63) q68 (@HeckeWeil.Money.weakenEq q26 _ (@Real.log_inv q23))
                                                             have q70 := HeckeWeil.Money.payLeaf 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                             have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q70
                                                             have q72 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q71)
                                                             let q73 := q24 + (q64 + q30) + q35
                                                             let q74 := q73 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q75 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56 + q52
                                                             let q76 := q75 + q74
                                                             have q77 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q76 (q57 + q74) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q74 _ q72)
                                                             have q78 := HeckeWeil.Money.payLeaf 20480000 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q78
                                                             have q80 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q79
                                                             have q81 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q80)
                                                             have q82 := HeckeWeil.Money.payScale 20480000 1 q76
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 40960000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56 + q52 + q74)
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q74 _ q81)
                                                             have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q82 (@HeckeWeil.Money.flipEq _ _
                                                               (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                             have q84 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             have q85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q84
                                                             have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q85
                                                             have q87 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q86)
                                                             have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q81) q87 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                             have q89 := HeckeWeil.Money.stepLL _ _ _ q69 (HeckeWeil.Money.stepLL _ _ _ q83 q88)
                                                             have q90 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log 1)
                                                             have q91 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q90)
                                                             let q92 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q93 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q91)
                                                             have q94 := HeckeWeil.Money.payLe _ _ _ _ _ _ q93 (@HeckeWeil.Money.payZero 40960000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                             have q95 := HeckeWeil.Money.payRight _ _ _ q51 _ (@HeckeWeil.Money.payRight 20480000 _ q20 q17 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q19 _
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 _)))
                                                             let q96 := HeckeWeil.Money.scale 40960000 (Real.log 1) + q55
                                                             let q97 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q96
                                                             have q98 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q95)
                                                             have q99 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))
                                                             have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q99
                                                             have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q100
                                                             have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q101
                                                             let q103 := q17 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + q19)
                                                             let q104 := q51 + q103
                                                             let q105 := q97 + q104
                                                             have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q102)
                                                             let q107 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q108 := q105 + q107
                                                             have q109 := HeckeWeil.Money.payScale 20480000 1 (q105 + q92) q108 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) q106
                                                             have q110 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))
                                                             have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 3 0))) _ q110
                                                             have q112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q111
                                                             have q113 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q112)
                                                             have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ q98 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q109 q113) (@HeckeWeil.Money.weakenEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 39999999999999999999999999999999999999999 9094947017729282379150390624 1 4398046511103 rfl))
                                                             have q115 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000 860160000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q115
                                                             have q117 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q116
                                                             have q118 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q117)
                                                             have q119 := HeckeWeil.Money.payScale 20480000 42 q108
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q96 + q104 + q107) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q107 _ q118)
                                                             have q120 := HeckeWeil.Money.payLeaf 40960000 20480000 (Real.log 1)
                                                             have q121 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q120)
                                                             have q122 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q121)
                                                             have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q119 q122) (@HeckeWeil.Money.weakenEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 4398046511103 1 42 0 rfl))
                                                             have q124 := HeckeWeil.Money.stepLL _ _ _ q94 (HeckeWeil.Money.stepLL _ _ _ q114 q123)
                                                             have q125 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                             have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0))) _ q125
                                                             have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q126
                                                             have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q127
                                                             let q129 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 61440000 (Real.log 1) + q55) + q104
                                                             have q130 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q128)
                                                             let q131 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 81920000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 409600000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q132 := HeckeWeil.Money.payScale 20480000 2 (q129 + q92) (q129 + q131) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q130
                                                             have q133 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log 1)
                                                             have q134 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q133)
                                                             have q135 := HeckeWeil.Money.payLeft _ _ _ q131 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q134)
                                                             have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 q92 q107 _ _ (HeckeWeil.Money.payRight _ _ _ q73 _ q102))
                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 q135) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9094947017729282379150390624 95367431640624 2 0 rfl))
                                                             have q137 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q137
                                                             have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q138
                                                             have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q139
                                                             let q141 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56 + q104
                                                             have q142 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q140)
                                                             let q143 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 819200000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q144 := HeckeWeil.Money.payScale 40960000 10 (q141 + q92) (q141 + q143) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q142
                                                             have q145 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                                                             have q146 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q145)
                                                             have q147 := HeckeWeil.Money.payLeft _ _ _ q143 _ (HeckeWeil.Money.payLeft _ _ _ q104 _ q146)
                                                             have q148 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 q92 q131 _ _ (HeckeWeil.Money.payRight _ _ _ q73 _ q128))
                                                               (HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 q147) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl))
                                                             have q149 := HeckeWeil.Money.payLeaf 798720000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q149
                                                             have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q150
                                                             have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q151
                                                             let q153 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + q55)
                                                             let q154 := q153 + q104
                                                             have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q152)
                                                             let q156 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q157 := HeckeWeil.Money.payScale 20480000 1 (q154 + q156) (q154 + (q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 819200000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q155
                                                             have q158 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                             have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q158
                                                             have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q159
                                                             have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q160
                                                             have q162 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q161)
                                                             have q163 := HeckeWeil.Money.payRight _ _ _ q153 _ (@HeckeWeil.Money.payLeft 20480000 q51 _ q103 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q50 _
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
                                                             have q164 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q157 q162) (HeckeWeil.Money.payLeft _ _ _ q156 _ q163) (@HeckeWeil.Money.flipEq _ _
                                                               (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                             have q165 := HeckeWeil.Money.stepLL _ _ _ q136 (HeckeWeil.Money.stepLL _ _ _ q148 q164)
                                                             have q166 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q61 q89) (HeckeWeil.Money.stepLL _ _ _ q124 q165)
                                                             let q167 := HeckeWeil.Money.scale 102400000 (Real.log 1) + q55
                                                             have q168 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q168
                                                             have q170 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q169
                                                             let q171 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q50
                                                             let q172 := q171 + q103
                                                             have q173 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q170)
                                                             let q174 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167
                                                             let q175 := q174 + q172
                                                             have q176 := HeckeWeil.Money.payScale 20480000 2 (q175 + q156)
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q172 + q156) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q156 _ q173)
                                                             have q177 := HeckeWeil.Money.payLeaf 102400000 20480000 (Real.log 1)
                                                             have q178 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372244490000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q177)
                                                             have q179 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q178)
                                                             have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 798720000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q158
                                                             have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0))) _ q180
                                                             have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q181
                                                             have q183 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q182)
                                                             have q184 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179) q183 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                             have q185 := HeckeWeil.Money.payRight _ _ _ q174 _ (@HeckeWeil.Money.payRight 20480000 _ q103 q171 q16 (@HeckeWeil.Money.payLeft 20480000 _ q17 _ q16
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q16)))
                                                             let q186 := q73 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q187 := HeckeWeil.Money.scale 0 q16
                                                             have q188 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0))
                                                             have q189 := HeckeWeil.Money.payRight _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q188)
                                                             have q190 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q189)
                                                             have q191 := HeckeWeil.Money.payRight _ _ _ q171 _ (@HeckeWeil.Money.payRight 20480000 q20 _ q187 q18 (@HeckeWeil.Money.payRight 20480000 q19 _ _ q18
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q18)))
                                                             have q192 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q191)
                                                             have q193 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q190) q192
                                                             have q194 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have q195 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                             have q196 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                             have q197 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                             have q198 := HeckeWeil.Money.NormLemma.tr _ _ _ q195 (HeckeWeil.Money.NormLemma.tr _ _ _ q196 q197)
                                                             have q199 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q198
                                                             have q200 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q199
                                                             have q201 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                             have q202 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q200 q201)
                                                             have q203 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q202
                                                             have q204 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                                             have q205 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q203 q204) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                             have q206 := HeckeWeil.Money.NormLemma.tr _ _ _ q205 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 1)
                                                               (@HeckeWeil.Money.NormLemma.qp_pow 199999999999999999999 0 2 39999999999999999999999999999999999999999 0 rfl))
                                                             have q207 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (2 * OfScientific.ofScientific 1 false 20) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (2 * C0) 2) q206
                                                             have q208 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q207
                                                             have q209 := HeckeWeil.Money.NormLemma.ticomm q14 (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)
                                                             have q210 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                             have q211 := HeckeWeil.Money.NormLemma.ticomm q4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                             have q212 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q210 q211)
                                                             have q213 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q212
                                                             have q214 := HeckeWeil.Money.NormLemma.tr _ _ _ q213 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                             have q215 := HeckeWeil.Money.NormLemma.tr _ (1 * (q4 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q214
                                                             have q216 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q215 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                             have q217 := HeckeWeil.Money.NormLemma.tr _ _ _ q216 (@HeckeWeil.Money.NormLemma.rpnat _ 1)
                                                             have q218 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (1 / L u) 2) q217
                                                             have q219 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q208 q209) q218
                                                             have q224 := HeckeWeil.Money.payLeft _ _ _ q35 _ (@HeckeWeil.Money.payRight 20480000 _ _ q24 q29 (@HeckeWeil.Money.payRight 20480000 _ q30 q64 q29
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q29)))
                                                             have q225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q224
                                                             let q226 := q187 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 q18)
                                                             let q227 := q171 + q226
                                                             have q228 := HeckeWeil.Money.payRight _ _ _ (q174 + q227) _ q225
                                                             have q229 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372203530000 20480000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q229
                                                             have q231 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q230
                                                             have q232 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q231)
                                                             let q233 := HeckeWeil.Money.scale 0 q29
                                                             have q234 := HeckeWeil.Money.payLeft _ _ _ (q24 + (q64 + q233) + q35 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q232
                                                             have q235 := HeckeWeil.Money.payLeft _ _ _ q35 _ (@HeckeWeil.Money.payRight 20480000 _ _ q24 q26 (@HeckeWeil.Money.payLeft 20480000 q64 q27 q233 q26
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q26)))
                                                             have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q235
                                                             have q237 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q227) _ q236
                                                             have q240 := HeckeWeil.Money.DB.scaleSame 39999999999999999999999999999999999999999 0 q14
                                                             have q243 := fun (q238 : 0 < q15) => have q242 := (fun (q239 : q14 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q240 q239) q238 :);
                                                               (HeckeWeil.Money.refuteLe _ _ q242 :)
                                                             have q244 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 3)
                                                               (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ _ q7 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q210 q211) (@HeckeWeil.Money.NormLemma.qp_nat 2))
                                                               (@HeckeWeil.Money.NormLemma.rpnat q7 2))
                                                             have q245 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q244)
                                                             have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 (L u ^ 3 :)) q245
                                                             have q247 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q246
                                                             have q252 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                             have q253 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q252)
                                                             have q254 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400000 (Real.log 1) + (HeckeWeil.Money.scale 0 q5 + q54))) _ q253
                                                             let q255 := q24 + (q27 + q233)
                                                             let q256 := q255 + q35 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q257 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeaf 0 20480000 q5)
                                                             have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ q257
                                                             have q259 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q258
                                                             have q260 := HeckeWeil.Money.payLeft _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q227 _ q259)
                                                             have q261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q256 _ q254) q260
                                                             have q262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q5) _ (HeckeWeil.Money.payLeaf 40960000 20480000 q8)
                                                             have q263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ q262
                                                             have q264 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q263
                                                             let q265 := q51 + q226
                                                             have q266 := HeckeWeil.Money.payLeft _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q264)
                                                             have q271 := fun (q267 : 0 < q23) => have q270 := (fun (q268 : q7 ≤ 0) => have q269 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q7 1) q268 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q269 q267 :) :); (HeckeWeil.Money.refuteLe _ _ q270 :)
                                                             have q276 := fun (q272 : 0 < q25) => have q275 := (fun (q273 : q23 ≤ 0) => have q274 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q23) q273 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q274 q272 :) :); (HeckeWeil.Money.refuteLe _ _ q275 :)
                                                             have q281 := fun (q277 : 0 < q28) => have q280 := (fun (q278 : q25 ≤ 0) => have q279 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q25) q278 :);
                                                               (HeckeWeil.Money.absurdLe _ _ q279 q277 :) :); (HeckeWeil.Money.refuteLe _ _ q280 :)
                                                             have q285 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             have q286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log q33) + HeckeWeil.Money.scale 0 (Real.log q32)) _ q285
                                                             have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q255 _ q286)
                                                             let q288 := HeckeWeil.Money.scale 61440000 q8
                                                             let q289 := HeckeWeil.Money.scale 102400000 (Real.log 1) + (HeckeWeil.Money.scale 0 q5 + q288)
                                                             let q290 := HeckeWeil.Money.scale 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q289 + q265
                                                             have q291 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log q32)
                                                             have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log q33)) _ q291
                                                             have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q292
                                                             have q294 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q255 _ q293)
                                                             have q295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q290 _ q287) (HeckeWeil.Money.payRight _ _ _ q290 _ q294)
                                                             have q296 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log q33)
                                                             have q297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q32)) _ q296
                                                             have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q297
                                                             have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q255 _ q298)
                                                             let q301 := HeckeWeil.Money.scale 1 q7
                                                             let q302 := HeckeWeil.Money.scale 100 q4
                                                             let q304 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q32)
                                                             let q308 := HeckeWeil.Money.scale 0 q7
                                                             let q309 := HeckeWeil.Money.scale 100 q33 + HeckeWeil.Money.scale 100 q304
                                                             let q310 := q302 + q308 + q309
                                                             have q311 := HeckeWeil.Money.payScale 1 1 q310 (q302 + q301 + q309) q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 _ q301 q302 q7
                                                               (@HeckeWeil.Money.payLeaf 0 1 q7)))
                                                             have q312 := HeckeWeil.Money.payScale 1 100 q310 (HeckeWeil.Money.scale 200 q4 + q308 + q309) q4 (@HeckeWeil.Money.payLeft 100 _ _ q309 q4
                                                               (@HeckeWeil.Money.payLeft 100 q302 _ q308 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                                             have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q33) _ (HeckeWeil.Money.payLeaf 0 100 q304)
                                                             have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q308) _ q314
                                                             have q316 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q304) _ (HeckeWeil.Money.payLeaf 100 100 q33)
                                                             have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q308) _ q316
                                                             have q319 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q4 + q308 + (HeckeWeil.Money.scale 200 q33 + HeckeWeil.Money.scale 0 q304))
                                                             have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                                                             have q321 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q33 + HeckeWeil.Money.scale 0 q304) _ q320
                                                             have q327 := fun (q300 : q301 = q302) (q303 : q304 = q33) (q305 : 0 < q7) (q306 : q4 ≤ q304) => have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q312
                                                               (HeckeWeil.Money.weakenEq _ _ q300) :); have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q317 (HeckeWeil.Money.weakenEq _ _ q303) :);
                                                               have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q302 _ q301 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
                                                               (@HeckeWeil.Money.payRight 100 _ q309 _ q304 q314) q306 :); have q326 := (fun (q307 : q33 ≤ 0) => have q323 := (HeckeWeil.Money.stepLL _ _ _
                                                               (@HeckeWeil.Money.payLe 100 _ _ _ q33 _ (@HeckeWeil.Money.payRight 100 _ _ _ q33 q316) (@HeckeWeil.Money.payZero 100 _) q307) q322 :); have q324 := (HeckeWeil.Money.stepTL _ _ _
                                                               (HeckeWeil.Money.payLt _ _ _ _ _ _ q319 q321 q305) q323 :); have q325 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q313 q318) q324 :);
                                                               (HeckeWeil.Money.crash _ q325 :) :); (HeckeWeil.Money.refuteLe _ _ q326 :)
                                                             have q328 := HeckeWeil.Money.NormLemma.ticomm q32 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q329 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have q330 := HeckeWeil.Money.DB.rpPos _ q32 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                             have q331 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q32)
                                                             have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q331
                                                             have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q332
                                                             have q334 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (r u))) q333
                                                             have q335 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q334 (r_eq u))
                                                             have q336 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q334 (r_eq u))
                                                             have q337 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q330 q335) q336
                                                             have q341 := HeckeWeil.Money.payLeaf 0 1419468799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1
                                                             have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q341
                                                             have q343 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q342)
                                                             let q344 := HeckeWeil.Money.scale 40960000 (Real.log q33)
                                                             let q345 := q255 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q344 + HeckeWeil.Money.scale 0 (Real.log q32)))
                                                             let q346 := q345 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             let q347 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q289 + q265 + q346
                                                             have q348 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998136865564 6931 q347 (q290 + q346) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q346 _ q343)
                                                             have q349 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981372224010000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981368655640000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q349
                                                             have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q350
                                                             have q352 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q351)
                                                             let q353 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999962740879650000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q289 + q265 + q346
                                                             have q354 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998136865564 10000 q347 q353 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q346 _ q352)
                                                             have q355 := HeckeWeil.Money.payLt _ _ _ _ _ _ q348 q354 HeckeWeil.Money.LogConst.lower
                                                             have q357 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371343370000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q357
                                                             have q359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q358
                                                             have q360 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q359)
                                                             let q361 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q289 + q265 + q346
                                                             have q362 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998137134337 10000 q361 q353 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q346 _ q360)
                                                             have q363 := HeckeWeil.Money.payLeaf 0 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1
                                                             have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q363
                                                             have q365 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q364)
                                                             let q366 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q289
                                                             let q367 := q366 + q265
                                                             have q368 := HeckeWeil.Money.payScale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998137134337 6932 q361 (q367 + q346) 1
                                                               (HeckeWeil.Money.payLeft _ _ _ q346 _ q365)
                                                             have q369 := HeckeWeil.Money.payLt _ _ _ _ _ _ q362 q368 HeckeWeil.Money.LogConst.upper
                                                             have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q344 _ q291)
                                                             have q371 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q255 _ q370)
                                                             have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                               (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                             have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q372
                                                             have q374 := HeckeWeil.Money.NormLemma.tr _ _ _ q373 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                             have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q374
                                                             have q376 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q375) (HeckeWeil.Money.NormLemma.rr q32)
                                                             have q377 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q376 (t_big u))
                                                             have q378 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ q346 q367 _ (@HeckeWeil.Money.payRight 20480000 _ _ q345 _
                                                               (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ q85))) (HeckeWeil.Money.payRight _ _ _ q367 _ q371) q377
                                                             have q379 := HeckeWeil.Money.payRight _ _ _ q51 _ (@HeckeWeil.Money.payRight 20480000 q20 _ q187 q18 (@HeckeWeil.Money.payRight 20480000 q19 _ _ q18
                                                               (@HeckeWeil.Money.payLeaf 20480000 20480000 q18)))
                                                             let q380 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q344 + HeckeWeil.Money.scale 20480000 (Real.log q32))
                                                             have q381 := HeckeWeil.Money.payLeft _ _ _ (q255 + q380 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q366 _ q379)
                                                             have q382 := HeckeWeil.Money.payLeft _ _ _ q380 _ (@HeckeWeil.Money.payRight 20480000 _ _ q24 q29 (@HeckeWeil.Money.payRight 20480000 q233 q30 q27 q29
                                                               (@HeckeWeil.Money.payLeaf 0 20480000 q29)))
                                                             have q383 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q382
                                                             let q384 := q187 + q20
                                                             have q385 := HeckeWeil.Money.payRight _ _ _ (q366 + (q51 + q384)) _ q383
                                                             have q388 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeaf 0 20480000 q16)
                                                             have q389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q12 + HeckeWeil.Money.scale 20480000 q13)) _ q388
                                                             let q390 := q31 + q380 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q391 := HeckeWeil.Money.payLeft _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q366 _ q389)
                                                             have q394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                               (@HeckeWeil.Money.payRight 20480000 _ q380 q31 _ (@HeckeWeil.Money.payRight 20480000 q34 _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ q344 _ _ q296)))
                                                             have q395 := HeckeWeil.Money.payRight _ _ _ (q366 + q22) _ q394
                                                             have q396 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payLeaf 0 20480000 q5)
                                                             have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log 1)) _ q396
                                                             have q398 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q397
                                                             let q399 := q31 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q34) + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                             have q400 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q398)
                                                             have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q304) _ (HeckeWeil.Money.payLeaf 0 1 q33)
                                                             have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q404
                                                             have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q33) _ (HeckeWeil.Money.payLeaf 1 1 q304)
                                                             have q407 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q406
                                                             have q412 := fun (q401 : q304 = q33) (q402 : q304 ≤ q4) => have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q405 q407 (HeckeWeil.Money.flipEq _ _ q401) :); have q411 := (fun
                                                               (q403 : q4 < q33) => have q409 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q304 q4 q407 (@HeckeWeil.Money.payLeft 1 _ _ _ q4
                                                               (@HeckeWeil.Money.payLeaf 1 1 q4)) q402) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q33 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q405 q403) :);
                                                               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q408 q409) :) :); (HeckeWeil.Money.refuteLt _ _ q411 :)
                                                             have q413 := HeckeWeil.Money.protectCut _ q412 (HeckeWeil.Money.DB.rpLog _ _ _ q328 q329) (HeckeWeil.Money.DB.logPosLe _ _ q330 q335)
                                                             have q416 := HeckeWeil.Money.payLeaf 81920000 20480000 (Real.log 1)
                                                             have q417 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ (q6 + q288) _ q416)
                                                             have q418 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q417)
                                                             let q419 := HeckeWeil.Money.scale 81920000 (Real.log 1) + (q6 + q288)
                                                             have q420 := HeckeWeil.Money.payLeaf 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q420
                                                             have q422 := HeckeWeil.Money.payRight _ _ _
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1) _ q421
                                                             have q423 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q422)
                                                             let q424 := HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369577240000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q22
                                                             have q425 := HeckeWeil.Money.payScale 20480000 2
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981369536280000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q22 + q399) (q424 + q399) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q399 _ q423)
                                                             have q426 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 9094947017729282379150390624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
                                                               (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4398046511103 0)) + (HeckeWeil.Money.scale 798720000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                               (@HeckeWeil.Money.payRight 20480000 _ q35 q31 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q34 _ q285))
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
                                                             have q445 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q444)
                                                             let q446 := q424 + q37
                                                             have q447 := HeckeWeil.Money.payScale 95000 4096 q446 (q424 + (q36 + (HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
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
                                                             have q451 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q450)
                                                             have q452 := HeckeWeil.Money.payScale 95000 19022 q446
                                                               (HeckeWeil.Money.scale 1419673599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987086615224084 1 + (HeckeWeil.Money.scale 20480000
                                                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981371384330000
                                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q419 + q22 + q37) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q37 _ q451)
                                                             have q453 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                             have q454 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q427 q440) (HeckeWeil.Money.payLe _ _ _ _ _ _ q447 q452 q453)
                                                             have q458 := fun (q1 : (¬len (Blocks.mask b I) * (2 * C0) ^ 2 ≤ (1 / L u) ^ 2 :)) => have q220 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q219 q1) :);
                                                               have q221 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.evenNN _ 1) q220 :); have q222 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q221) :);
                                                               have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q185) q193 q222 :); have q248 := (HeckeWeil.Money.stepTL _ _ _
                                                               (HeckeWeil.Money.protectCut _ q243 q221) (HeckeWeil.Money.Translate.yes _ _ q247 tail) :); have q249 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q248) :);
                                                               have q250 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q228 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q234 q237) q249 :); have q251 := (HeckeWeil.Money.stepLL _ _ _ q184
                                                               (HeckeWeil.Money.stepLL _ _ _ q223 q250) :); have q282 := (HeckeWeil.Money.protectCut _ q276 (HeckeWeil.Money.protectCut _ q281 q248) :);
                                                               have q283 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q271 q282) :); have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q261 q266
                                                               (HeckeWeil.Money.flipEq _ _ q283) :); have q338 := (HeckeWeil.Money.protectCut _ q327 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.rpLog _ _ _ q328 q329)
                                                               (HeckeWeil.Money.protectCut _ q271 q282) q337 :); have q339 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q338) :);
                                                               have q340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q295 (HeckeWeil.Money.payRight _ _ _ q290 _ q299) q339 :); have q356 := (HeckeWeil.Money.stepLT _ _ _ q284
                                                               (HeckeWeil.Money.stepLT _ _ _ q340 q355) :); have q386 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q243 q221)
                                                               (HeckeWeil.Money.Translate.yes _ _ q247 tail) :); have q387 := (HeckeWeil.Money.stepLL _ _ _ q378 (HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q385 q386) :);
                                                               have q392 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.evenPos _ 2 (@HeckeWeil.Money.DB.Same.pos q7 _ (@HeckeWeil.Money.DB.invSame q7)
                                                               (HeckeWeil.Money.protectCut _ q271 q282))) q220 :); have q393 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ q13
                                                               (@HeckeWeil.Money.payRight 20480000 _ _ q366 q13 (@HeckeWeil.Money.payLeft 20480000 _ q51 q384 q13 q45))) q391 q392 :); have q414 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                               (HeckeWeil.Money.Bridge.right q33) _ _ _ (HeckeWeil.Money.Bridge.right q4) q338 q413 :); have q415 := (HeckeWeil.Money.stepTL _ _ _ q393
                                                               (HeckeWeil.Money.payLe _ _ _ _ _ _ q395 q400 q414) :); have q455 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q369 q387)
                                                               (HeckeWeil.Money.stepTL _ _ _ q415 q454) :); have q456 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q251 q356) q455 :);
                                                               (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q166 q456) :)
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

end OAI.NumberTheory.ShaFiniteness.Jets.Workshop
