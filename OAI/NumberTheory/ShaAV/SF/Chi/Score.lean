-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Slots

/- Modified from ShaFiniteness.Chi.Score; see also credits in ShaFiniteness. -/

/-!
# Marker charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR

variable (u : ParamV) (q : ℚ)

def multV := scale q * u.P * u.L

def cashV := multV u q * u.P

lemma mult_posV : 0 < multV u q := by (set_option backward.isDefEq.respectTransparency false in
                                       have qq2 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq3 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq2 qq3)
                                       let qq5 : ℝ := Nat.cast (Param.r u.base)
                                       have qq6 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
                                       have qq7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ qq6
                                       have qq8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log qq5)) _ qq7
                                       have qq9 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
                                       have qq10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ qq9
                                       have qq11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log qq5)) _ qq10
                                       have qq12 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq13 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                       have qq14 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq13
                                       have qq15 := HeckeWeil.Money.Translate.yes _ _ qq14 (Param.r_eq u.base)
                                       have qq16 := HeckeWeil.Money.DB.logPosLe _ _ qq12 (HeckeWeil.Money.flipEq _ _ qq15)
                                       have qq17 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq11 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) qq16
                                       have qq18 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq8 qq11 qq4) qq17
                                       let qq20 := Real.log qq5 * (ParamV.P u * scale q)
                                       have qq25 := fun (qq19 : qq20 ≤ 0) (qq21 : 0 < ParamV.P u * scale q) => have qq24 := (fun (qq22 : 0 < Real.log qq5) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq22 qq21) qq19 :);
                                         (HeckeWeil.Money.refuteLt _ _ qq24 :)
                                       have qq30 := fun (qq26 : HeckeWeil.Money.NormLemma.qp 99 0 * qq20 ≤ 0) => have qq29 := (fun (qq27 : 0 < qq20) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos qq20 _
                                         (@HeckeWeil.Money.DB.scaleSame 99 0 qq20) qq27) qq26 :); (HeckeWeil.Money.refuteLt _ _ qq29 :)
                                       have qq31 := HeckeWeil.Money.NormLemma.ticomm (scale q) (ParamV.P u)
                                       have qq32 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Real.log qq5)) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                       have qq33 := HeckeWeil.Money.NormLemma.ticomm (Real.log qq5) (HeckeWeil.Money.NormLemma.qp 99 0)
                                       have qq34 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq31 (HeckeWeil.Money.NormLemma.tr _ _ _ qq32 qq33)
                                       have qq35 := HeckeWeil.Money.NormLemma.tr _ _ _ qq34 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ _ _))
                                       have qq36 := HeckeWeil.Money.Translate.r_lt _ (multV u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq35
                                       have qq38 := HeckeWeil.Money.stepTL _ _ _ qq12 (HeckeWeil.Money.flipEq _ _ qq15)
                                       have qq39 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                         (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq5 99))
                                       have qq40 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq39 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                       have qq41 := HeckeWeil.Money.Translate.yes _ _ qq40 (@And.left _ _ (@ParamV.P_bounds u))
                                       have qq42 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq38) qq41
                                       have qq44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1)
                                         (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log qq5))
                                       have qq45 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) (Real.log qq5) + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                         (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
                                       have qq54 := fun (qq46 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq47 : HeckeWeil.Money.scale 10000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq49 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                         (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq46 :); have qq50 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq47 :);
                                         have qq53 := (fun (qq48 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq51 := (HeckeWeil.Money.stepTL _ _ _ qq50 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                         (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq48) :); (HeckeWeil.Money.crash _
                                         (HeckeWeil.Money.stepTT _ _ _ qq49 qq51) :) :); (HeckeWeil.Money.refuteLe _ _ qq53 :)
                                       have qq55 := HeckeWeil.Money.protectCut _ qq54 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                       have qq56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have qq57 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                       have qq58 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq57
                                       have qq59 := HeckeWeil.Money.NormLemma.tr _ _ _ qq58 (@HeckeWeil.Money.NormLemma.ti1' _)
                                       have qq60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq59
                                       have qq61 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq60) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.base.t))
                                       have qq62 := HeckeWeil.Money.Translate.yes _ _ qq61 (Param.t_big u.base)
                                       have qq63 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq62
                                       have qq64 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq45 qq8 (HeckeWeil.Money.DB.mulPP _ _ qq55 qq63)
                                       have qq67 := fun (qq1 : ¬0 < multV u q) => have qq37 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq36 qq1) :); have qq43 := (HeckeWeil.Money.protectCut _ qq25
                                         (HeckeWeil.Money.protectCut _ qq30 qq37) (HeckeWeil.Money.DB.mulPP _ _ qq42 (scale_pos q)) :); have qq65 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq44 qq45 qq43) qq64 :);
                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq18 qq65) :)
                                       exact Classical.byContradiction qq67)

lemma cash_posV : 0 < cashV u q := by (set_option backward.isDefEq.respectTransparency false in
                                       let qq2 := u.base
                                       have qq3 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast qq2.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq4 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq5 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq3 qq4)
                                       let qq6 := Real.log (Nat.cast (Param.r qq2))
                                       have qq7 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast qq2.t)
                                       have qq8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast qq2.t)))) _ qq7
                                       have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq8
                                       have qq10 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast qq2.t)))
                                       have qq11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast qq2.t)) _ qq10
                                       have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq11
                                       have qq13 := HeckeWeil.Money.DB.rpPos _ (Nat.cast qq2.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq14 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r qq2))
                                       have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 qq2.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                       have qq16 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq14 qq15) (Param.r_eq qq2)
                                       have qq17 := HeckeWeil.Money.DB.logPosLe _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq16)
                                       have qq18 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq12 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq17
                                       have qq19 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq9 qq12 qq5) qq18
                                       let qq21 := ParamV.P u * (ParamV.P u * scale q)
                                       let qq22 := qq6 * qq21
                                       have qq27 := fun (qq20 : qq22 ≤ 0) (qq23 : 0 < qq21) => have qq26 := (fun (qq24 : 0 < qq6) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq24 qq23) qq20 :);
                                         (HeckeWeil.Money.refuteLt _ _ qq26 :)
                                       have qq32 := fun (qq28 : HeckeWeil.Money.NormLemma.qp 99 0 * qq22 ≤ 0) => have qq31 := (fun (qq29 : 0 < qq22) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos qq22 _
                                         (@HeckeWeil.Money.DB.scaleSame 99 0 qq22) qq29) qq28 :); (HeckeWeil.Money.refuteLt _ _ qq31 :)
                                       have qq33 := HeckeWeil.Money.NormLemma.ticomm (scale q) (ParamV.P u)
                                       have qq34 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq33 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq6 qq6 _ _ (@HeckeWeil.Money.NormLemma.rr qq6)
                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq6 _))
                                       have qq35 := HeckeWeil.Money.NormLemma.tr _ _ _ qq34 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq6 _))
                                       have qq36 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq35 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                       have qq37 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                                       have qq38 := HeckeWeil.Money.NormLemma.tiass qq6 (ParamV.P u * scale q) (ParamV.P u)
                                       have qq39 := HeckeWeil.Money.NormLemma.tr _ _ _ qq38 (@HeckeWeil.Money.NormLemma.co₂ _ qq6 qq6 _ qq21 (@HeckeWeil.Money.NormLemma.rr qq6) (@HeckeWeil.Money.NormLemma.tr _ _ qq21
                                         (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq33)))
                                       have qq40 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq37 qq39
                                       have qq41 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq40
                                       have qq42 := HeckeWeil.Money.Translate.r_lt _ (cashV u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq36 qq41)
                                       have qq44 := HeckeWeil.Money.stepTL _ _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq16)
                                       have qq45 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r qq2)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                         (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq14 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                       have qq46 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq45 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                       have qq47 := HeckeWeil.Money.Translate.yes _ _ qq46 (@And.left _ _ (@ParamV.P_bounds u))
                                       have qq48 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq44) qq47
                                       have qq49 := HeckeWeil.Money.DB.mulPP _ _ qq48 (HeckeWeil.Money.DB.mulPP _ _ qq48 (scale_pos q))
                                       have qq51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast qq2.t) + HeckeWeil.Money.scale (nat_lit 1)
                                         (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast qq2.t)))) _ (HeckeWeil.Money.payLeaf 1 1 qq6)
                                       have qq52 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) qq6 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                         (nat_lit 0)) * Nat.cast qq2.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast qq2.t)))))
                                       have qq61 := fun (qq53 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq54 : HeckeWeil.Money.scale 10000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq56 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                         (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq53 :); have qq57 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq54 :);
                                         have qq60 := (fun (qq55 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq58 := (HeckeWeil.Money.stepTL _ _ _ qq57 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                         (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq55) :); (HeckeWeil.Money.crash _
                                         (HeckeWeil.Money.stepTT _ _ _ qq56 qq58) :) :); (HeckeWeil.Money.refuteLe _ _ qq60 :)
                                       have qq62 := HeckeWeil.Money.protectCut _ qq61 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                       have qq63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                       have qq65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq64
                                       have qq66 := HeckeWeil.Money.NormLemma.tr _ _ _ qq65 (@HeckeWeil.Money.NormLemma.ti1' _)
                                       have qq67 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq66
                                       have qq68 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq67) (HeckeWeil.Money.NormLemma.rr (Nat.cast qq2.t))
                                       have qq69 := HeckeWeil.Money.Translate.yes _ _ qq68 (Param.t_big qq2)
                                       have qq70 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq69
                                       have qq71 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq52 qq9 (HeckeWeil.Money.DB.mulPP _ _ qq62 qq70)
                                       have qq74 := fun (qq1 : ¬0 < cashV u q) => have qq43 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq42 qq1) :); have qq50 := (HeckeWeil.Money.protectCut _ qq27
                                         (HeckeWeil.Money.protectCut _ qq32 qq43) qq49 :); have qq72 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq51 qq52 qq50) qq71 :);
                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq19 qq72) :)
                                       exact Classical.byContradiction qq74)

lemma has_gridV : ∃ g : Levels,
    g.lo = -(2 * cashV u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 :=
  Levels.exists_fine (by (set_option backward.isDefEq.respectTransparency false in
                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have qq3 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq4 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq5 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq3 qq4)
                          let qq6 : ℝ := Nat.cast (Param.r u.base)
                          let qq7 := Real.log qq6
                          have qq8 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
                          have qq9 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ qq8
                          have qq10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq9
                          have qq11 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
                          have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ qq11
                          have qq13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq12
                          have qq14 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                            (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                          have qq16 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) qq15
                          have qq17 := HeckeWeil.Money.Translate.yes _ _ qq16 (Param.r_eq u.base)
                          have qq18 := HeckeWeil.Money.DB.logPosLe _ _ qq14 (HeckeWeil.Money.flipEq _ _ qq17)
                          have qq19 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq13 (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq18
                          have qq20 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq10 qq13 qq5) qq19
                          let qq22 := ParamV.P u * (ParamV.P u * scale q)
                          let qq23 := qq7 * qq22
                          have qq28 := fun (qq21 : qq23 < 0) (qq24 : 0 ≤ qq22) => have qq27 := (fun (qq25 : 0 ≤ qq7) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq25 qq24) qq21 :); (HeckeWeil.Money.refuteLe _ _ qq27 :)
                          let qq30 := HeckeWeil.Money.NormLemma.qp 199 0 * qq23
                          have qq34 := fun (qq29 : qq30 < 0) => have qq33 := (fun (qq31 : 0 ≤ qq23) => have qq32 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 199 0 qq23) qq31 :);
                            (HeckeWeil.Money.absurdLe _ _ qq32 qq29 :) :); (HeckeWeil.Money.refuteLe _ _ qq33 :)
                          have qq39 := fun (qq35 : 0 < -qq30) => have qq38 := (fun (qq36 : 0 ≤ qq30) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.negGe _ qq36) qq35 :); (HeckeWeil.Money.refuteLe _ _ qq38 :)
                          have qq40 := HeckeWeil.Money.NormLemma.ticomm (scale q) (ParamV.P u)
                          have qq41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq40 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ _ (@HeckeWeil.Money.NormLemma.rr qq7)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq7 _))
                          have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ qq41 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq7 _))
                          have qq43 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq42 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                          have qq44 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                          have qq45 := HeckeWeil.Money.NormLemma.tiass qq7 (ParamV.P u * scale q) (ParamV.P u)
                          have qq46 := HeckeWeil.Money.NormLemma.tr _ _ _ qq45 (@HeckeWeil.Money.NormLemma.co₂ _ qq7 qq7 _ qq22 (@HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.tr _ _ qq22
                            (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq40)))
                          have qq47 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq44 qq46
                          have qq48 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq47
                          have qq49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq43 qq48)
                          have qq50 := HeckeWeil.Money.NormLemma.tr _ _ _ qq49 (@HeckeWeil.Money.NormLemma.tr _ _ qq30 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq23) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq23 qq23
                            (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl) (@HeckeWeil.Money.NormLemma.rr qq23)))
                          have qq51 := HeckeWeil.Money.Translate.r_le (-(2 * cashV u q)) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ qq50) (HeckeWeil.Money.NormLemma.rr 0)
                          have qq54 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                            (@HeckeWeil.Money.NormLemma.co₂ _ qq6 qq6 _ _ (HeckeWeil.Money.NormLemma.rr qq6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq6 99))
                          have qq55 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq54 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                          have qq56 := HeckeWeil.Money.Translate.yes _ _ qq55 (@And.left _ _ (@ParamV.P_bounds u))
                          have qq57 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq6 50) qq56
                          have qq58 := HeckeWeil.Money.DB.mulNN _ _ qq57 (HeckeWeil.Money.relax _ _ (scale_pos q))
                          have qq60 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log
                            (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 qq7)
                          have qq61 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) qq7 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                            (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
                          have qq70 := fun (qq62 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq63 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq65 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq62 :);
                            have qq66 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                            (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq63 :); have qq69 := (fun (qq64 : Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq67 := (HeckeWeil.Money.stepTL _ _ _ qq66 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq64) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq65 qq67) :) :); (HeckeWeil.Money.refuteLe _ _ qq69 :)
                          have qq71 := HeckeWeil.Money.protectCut _ qq70 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have qq72 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have qq73 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                            (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have qq74 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq73
                          have qq75 := HeckeWeil.Money.NormLemma.tr _ _ _ qq74 (@HeckeWeil.Money.NormLemma.ti1' _)
                          have qq76 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq75
                          have qq77 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq76) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.base.t))
                          have qq78 := HeckeWeil.Money.Translate.yes _ _ qq77 (Param.t_big u.base)
                          have qq79 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq78
                          have qq80 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq61 qq10 (HeckeWeil.Money.DB.mulPP _ _ qq71 qq79)
                          have qq83 := fun (qq1 : ¬-(2 * cashV u q) ≤ 0) => have qq52 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq51 qq1) :); have qq53 := (HeckeWeil.Money.protectCut _ qq34
                            (HeckeWeil.Money.protectCut _ qq39 qq52) :); have qq59 := (HeckeWeil.Money.protectCut _ qq28 qq53 (HeckeWeil.Money.DB.mulNN _ _ qq57 qq58) :); have qq81 := (HeckeWeil.Money.stepTT _ _ _
                            (HeckeWeil.Money.payLt _ _ _ _ _ _ qq60 qq61 qq59) qq80 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq20 qq81) :)
                          exact Classical.byContradiction qq83)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let qq2 := scale q
                                                                      have qq3 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                      have qq4 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                                      have qq5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                                                      have qq6 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq4 qq5) (Param.r_eq u.base)
                                                                      have qq7 := HeckeWeil.Money.stepTL _ _ _ qq3 (HeckeWeil.Money.flipEq _ _ qq6)
                                                                      have qq8 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _
                                                                        (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq4
                                                                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                                      have qq9 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq8 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                      have qq10 := HeckeWeil.Money.Translate.yes _ _ qq9 (@And.left _ _ (@ParamV.P_bounds u))
                                                                      have qq11 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq7) qq10
                                                                      have qq16 := fun (qq12 : (ParamV.P u ^ 2 ≤ 0 :)) => have qq15 := (fun (qq13 : 0 < ParamV.P u) => HeckeWeil.Money.absurdLt _ _
                                                                        (HeckeWeil.Money.DB.evenPos _ 2 qq13) qq12 :); (HeckeWeil.Money.refuteLt _ _ qq15 :)
                                                                      let qq18 := (ParamV.P u ^ 2)⁻¹
                                                                      have qq22 := fun (qq17 : qq18 ≤ 0) => have qq21 := (fun (qq19 : (0 < ParamV.P u ^ 2 :)) => have qq20 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame
                                                                        (ParamV.P u ^ 2 :)) qq19 :); (HeckeWeil.Money.absurdLt _ _ qq20 qq17 :) :); (HeckeWeil.Money.refuteLt _ _ qq21 :)
                                                                      have qq28 := fun (qq23 : qq18 * qq2 ≤ 0) (qq24 : 0 < qq2) => have qq27 := (fun (qq25 : 0 < qq18) => HeckeWeil.Money.absurdLt _ _
                                                                        (HeckeWeil.Money.DB.mulPP _ _ qq25 qq24) qq23 :); (HeckeWeil.Money.refuteLt _ _ qq27 :)
                                                                      have qq29 := HeckeWeil.Money.Translate.rdiv qq2 (ParamV.P u ^ 2 :)
                                                                      have qq30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                      have qq31 := HeckeWeil.Money.NormLemma.tr _ _ _ qq30 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1)
                                                                      have qq32 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2) qq31
                                                                      have qq33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq32)
                                                                      have qq34 := HeckeWeil.Money.NormLemma.tr _ _ _ qq33 (HeckeWeil.Money.NormLemma.ticomm qq2 qq18)
                                                                      have qq35 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq29 qq34)
                                                                      have qq39 := fun (qq1 : (¬0 < qq2 / ParamV.P u ^ 2 :)) => have qq36 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq35 qq1) :);
                                                                        have qq37 := (HeckeWeil.Money.protectCut _ qq28 qq36 (scale_pos q) :); have qq38 := (HeckeWeil.Money.protectCut _ qq16 (HeckeWeil.Money.protectCut _ qq22 qq37) :);
                                                                        (HeckeWeil.Money.badPair _ _ qq11 qq38 :)
                                                                      exact Classical.byContradiction qq39))

def gridV := (has_gridV u q).choose

lemma loV : (gridV u q).lo = -(2 * cashV u q) := (has_gridV u q).choose_spec.1

lemma hiV : (gridV u q).hi = 0 := (has_gridV u q).choose_spec.2.1

lemma meshV : (gridV u q).mesh ≤ scale q / u.P ^ 2 := (has_gridV u q).choose_spec.2.2

def pullV (t : ℝ) : ℝ := (t + cashV u q) / multV u q

universe v
variable {X : Type v} [Flags X]

def chargeV (x : X) := (gridV u q).round (shift (dil (multV u q) x) (-cashV u q))

lemma supports_chargeV (x : X) : (gridV u q).Supports (chargeV u q x) :=
  (gridV u q).supports_round _

lemma cut_chargeV (x : X) (i : Fin (gridV u q).n) :
    cut (chargeV u q x) (gridV u q i.succ) = cut x (pullV u q (gridV u q i.succ)) := by
  rw [chargeV, Levels.cut_round, cut_shift, cut_dil (mult_posV ..), sub_neg_eq_add]
  rfl

lemma nearV [FlagTheory.{v}] {α : Type*} (m : Meter X) {r : TapeBits → α} (hr : Balanced r)
    (h : u.h ≤ Real.log (Nat.card α)) (k : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h)
    (one : rate X = 1) :
    dist (shift (chargeV u q (m.f u.base r)) (cashV u q))
        (dil (multV u q) (m.f u.base r)) ≤ scale q / u.P := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq1 := u.base
   let qq2 := multV u q
   have qq3 := @dist_shift_left X qqi1.toWBTCone.toAxial (chargeV u q (Meter.f m qq1 r)) (dil qq2 (Meter.f m qq1 r)) (cashV u q)
   let qq4 := scale q
   have qq5 := @congrArg _ Prop _ _ (fun _a => _a ≤ qq4 / ParamV.P u) qq3
   let qq6 := Levels.mesh (gridV u q)
   have qq7 := @congrArg _ Prop _ _ (fun _a => √(rate X) * qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) _a (Levels.hi (gridV u q))) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) (loV u q)
   have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq9 := @congrArg _ Prop _ _ (fun _a => √(rate X) * qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (-(2 * cashV u q)) _a) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) (hiV u q)
   have qq10 := @congrArg _ Prop _ _ (fun _a => √_a * qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (-(2 * cashV u q)) 0) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) one
   have qq11 := @congrArg _ Prop _ _ (fun _a => _a * qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (-(2 * cashV u q)) 0) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) Real.sqrt_one
   have qq12 := @one_mul ℝ instMulZeroOneClassOfSemiring.toMulOneClass qq6
   have qq13 := @congrArg _ Prop _ _ (fun _a => _a + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (-(2 * cashV u q)) 0) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) qq12
   have qq14 := (by linarith : (-(2 * (qq2 * ParamV.P u)) = qq2 * -ParamV.P u + -(qq2 * ParamV.P u)))
   have qq15 := @id (-(2 * cashV u q) = qq2 * -ParamV.P u + -cashV u q) qq14
   have qq16 := @congrArg _ Prop _ _ (fun _a => qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) _a 0) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) qq15
   have qq17 := (by norm_num : (0 = qq2 * ParamV.P u + -(qq2 * ParamV.P u)))
   have qq18 := @congrArg _ Prop _ _ (fun _a => qq6 + dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (qq2 * -ParamV.P u + -cashV u q) _a) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) (@id
     (0 = qq2 * ParamV.P u + -cashV u q) qq17)
   have qq19 := @shift_clip X qqi1.toWBTCone.toShiftLat (dil qq2 (Meter.f m qq1 r)) (qq2 * -ParamV.P u) (qq2 * ParamV.P u) (-cashV u q)
   have qq20 := @congrArg _ Prop _ _ (fun _a => qq6 + dist _a (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) (Eq.symm qq19)
   have qq21 := @dil_clip X qqi1.toWBTCone _ (LT.lt.le (mult_posV u q)) (Meter.f m qq1 r) (-ParamV.P u) (ParamV.P u)
   have qq22 := @congrArg _ Prop _ _ (fun _a => qq6 + dist (shift _a (-cashV u q)) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) ≤ qq4 / ParamV.P u) (Eq.symm qq21)
   have qq23 := @dist_shift X qqi1.toWBTCone.toAxial (dil qq2 (clip (Meter.f m qq1 r) (-ParamV.P u) (ParamV.P u))) (dil qq2 (Meter.f m qq1 r)) (-cashV u q)
   have qq24 := @congrArg _ Prop _ _ (fun _a => qq6 + _a ≤ qq4 / ParamV.P u) qq23
   have qq25 := @dist_dil X qqi1.toWBTCone.toAxialCone.toCone _ (LT.lt.le (mult_posV u q)) (clip (Meter.f m qq1 r) (-ParamV.P u) (ParamV.P u)) (Meter.f m qq1 r)
   have qq26 := @congrArg _ Prop _ _ (fun _a => qq6 + _a ≤ qq4 / ParamV.P u) qq25
   have qq27 := @dist_comm X qqi1.toWBTCone.toPseudoMetricSpace (clip (Meter.f m qq1 r) (-ParamV.P u) (ParamV.P u)) (Meter.f m qq1 r)
   have qq28 := @congrArg _ Prop _ _ (fun _a => qq6 + qq2 * _a ≤ qq4 / ParamV.P u) qq27
   let qq30 := dist (Meter.f m qq1 r) (clip (Meter.f m qq1 r) (-ParamV.P u) (ParamV.P u))
   let qq31 := qq6 + qq2 * qq30
   let qq32 := Real.log (ParamV.P u)⁻¹
   let qq33 := HeckeWeil.Money.scale 1733 qq32
   let qq34 := (ParamV.P u)⁻¹ * qq4
   let qq35 := Real.log qq34
   let qq36 := Real.log qq4
   let qq37 := HeckeWeil.Money.scale 1733 qq35 + HeckeWeil.Money.scale 1733 qq36
   let qq38 := qq33 + qq37
   let qq39 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq38
   let qq40 : ℝ := Nat.cast (Param.r qq1)
   let qq41 := Real.log qq40
   let qq42 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + HeckeWeil.Money.scale 173300 qq41
   let qq43 := Real.log (ParamV.P u)
   have qq44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 3466 1733 qq43)
   have qq45 := HeckeWeil.Money.payLeft _ _ _ qq39 _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq44)
   let qq46 := Real.log qq41
   let qq47 := ParamV.P u ^ 2
   let qq48 := Real.log qq47
   let qq49 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq46 + HeckeWeil.Money.scale 1733 qq48
   let qq50 := Real.log qq47⁻¹
   let qq51 := qq47⁻¹ * qq4
   let qq52 := Real.log qq51
   let qq53 := HeckeWeil.Money.scale 1733 qq52
   let qq54 := Real.log (qq40 ^ 100)
   let qq55 := HeckeWeil.Money.scale 1733 qq54
   let qq56 := qq55 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq57 : ℝ := Nat.cast qq1.t
   let qq58 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq57
   let qq59 := Real.log qq58
   let qq60 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq59
   let qq61 := Real.log qq57
   let qq62 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq61
   let qq63 := qq62 + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq64 := qq60 + qq63
   let qq65 := qq56 + qq64
   let qq66 := qq49 + (HeckeWeil.Money.scale 1733 qq50 + qq53) + qq65
   have qq67 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq45)
   let qq68 := qq42 + (HeckeWeil.Money.scale 5199 qq43 + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq69 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeaf 1733 1733 qq32)
   have qq70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _ qq69
   have qq71 := HeckeWeil.Money.payLeft _ _ _ qq66 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq70)
   have qq72 := HeckeWeil.Money.flipEq _ _ (Real.log_inv (ParamV.P u))
   let qq73 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log 1) + (HeckeWeil.Money.scale 3466 qq32 + qq37)
   have qq74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 1733 3466 qq43)
   have qq75 := HeckeWeil.Money.payLeft _ _ _ qq73 _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq74)
   let qq76 := HeckeWeil.Money.scale 1733 qq43 + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq77 := qq42 + qq76 + qq73
   have qq78 := HeckeWeil.Money.payScale 1733 2 (qq77 + qq66) (qq68 + qq73 + qq66) qq43 (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq75)
   have qq79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq46) _ (HeckeWeil.Money.payLeaf 1733 1733 qq48)
   have qq80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 qq50 + qq53) _ qq79
   have qq81 := HeckeWeil.Money.payRight _ _ _ qq77 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq80)
   have qq82 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 2)
   have qq83 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq67 qq71 qq72) (HeckeWeil.Money.payLe _ _ _ _ _ _ qq78 qq81 qq82)
   have qq84 := HeckeWeil.Money.payLeft _ _ _ qq53 _ (HeckeWeil.Money.payLeaf 0 1733 qq50)
   have qq85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq46 + HeckeWeil.Money.scale 3466 qq48) _ qq84
   have qq86 := HeckeWeil.Money.payRight _ _ _ qq77 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq85)
   have qq87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq50 + qq53) _ qq79
   have qq88 := HeckeWeil.Money.payRight _ _ _ qq77 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq87)
   have qq89 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq86 (HeckeWeil.Money.payNeg _ _ _ _ qq88) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv qq47))
   have qq90 := HeckeWeil.Money.payLeft _ _ _ qq73 _ (@HeckeWeil.Money.payLeft 173300 _ qq42 qq76 qq41 (@HeckeWeil.Money.payRight 173300 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 0 173300 qq41)))
   let qq91 := qq49 + (HeckeWeil.Money.scale 0 qq50 + qq53)
   let qq92 := qq91 + qq65
   let qq93 := HeckeWeil.Money.scale 0 qq41
   let qq94 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq93
   let qq95 := qq94 + qq76 + qq73
   have qq96 := HeckeWeil.Money.payScale 1733 100 (qq95 + qq92) (qq77 + qq92) qq41 (HeckeWeil.Money.payLeft _ _ _ qq92 _ qq90)
   have qq97 := HeckeWeil.Money.payRight _ _ _ qq91 _ (@HeckeWeil.Money.payLeft 1733 qq56 _ qq64 qq54 (@HeckeWeil.Money.payLeft 1733 qq55 _ _ qq54 (@HeckeWeil.Money.payLeaf 1733 1733 qq54)))
   have qq98 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq40 100)
   have qq99 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq96 (HeckeWeil.Money.payRight _ _ _ qq95 _ qq97) qq98
   have qq100 := HeckeWeil.Money.stepLL _ _ _ qq83 (HeckeWeil.Money.stepLL _ _ _ qq89 qq99)
   have qq101 := HeckeWeil.Money.payLeft _ _ _ qq73 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq94 qq76 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq93 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let qq102 := HeckeWeil.Money.scale 3466 qq54
   let qq103 := qq102 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq104 := qq91 + (qq103 + qq64)
   let qq105 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + qq93
   let qq106 := qq105 + qq76
   let qq107 := qq106 + qq73
   let qq108 := qq107 + qq104
   have qq109 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq108 (qq95 + qq104) 1
     (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq101)
   have qq110 := HeckeWeil.Money.payLeft _ _ _ qq73 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq76 _ qq105 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ _ _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 _)))
   have qq111 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1 qq108 (qq105 + (HeckeWeil.Money.scale 1733 qq43 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq73 + qq104)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq110)
   have qq112 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq109 qq111 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq113 := HeckeWeil.Money.payRight _ _ _ qq103 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq63 _ qq60 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq62 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 _)))
   have qq114 := HeckeWeil.Money.payRight _ _ _ qq107 _ (HeckeWeil.Money.payRight _ _ _ qq91 _ qq113)
   have qq115 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq110) qq114 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have qq116 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 58970934187398635718202819467925431045324800
     (Real.log 1)
   have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq116
   have qq118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 qq32 + qq37) _ qq117
   let qq119 := qq103 + (qq60 + (qq62 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   let qq120 := qq91 + qq119
   have qq121 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq106 _ qq118)
   have qq122 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _) qq121 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have qq123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 qq35 + HeckeWeil.Money.scale 0 qq36) _ (HeckeWeil.Money.payLeaf 1733 1733 qq32)
   have qq124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _ qq123
   have qq125 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq106 _ qq124)
   have qq126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 qq35) _ (HeckeWeil.Money.payLeaf 0 1733 qq36)
   have qq127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 qq32) _ qq126
   have qq128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _ qq127
   have qq129 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq106 _ qq128)
   have qq130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq36) _ (HeckeWeil.Money.payLeaf 1733 1733 qq35)
   have qq131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
     (HeckeWeil.Money.payRight _ _ _ qq33 _ qq130)
   have qq132 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq106 _ qq131)
   have qq133 := HeckeWeil.Money.DB.rpPos _ qq57 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq134 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 qq1.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq57 qq57
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq57)))
   have qq135 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq40) qq134
   have qq136 := HeckeWeil.Money.Translate.yes _ _ qq135 (Param.r_eq qq1)
   have qq137 := HeckeWeil.Money.stepTL _ _ _ qq133 (HeckeWeil.Money.flipEq _ _ qq136)
   have qq138 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq40 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ qq40 qq40 _ _ (HeckeWeil.Money.NormLemma.rr qq40) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq40 99))
   have qq139 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq138 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have qq140 := HeckeWeil.Money.Translate.yes _ _ qq139 (@And.left _ _ (@ParamV.P_bounds u))
   have qq141 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq137) qq140
   have qq142 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (ParamV.P u)) qq141
   have qq143 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q))
   have qq144 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq125 qq129) qq132 (HeckeWeil.Money.flipEq _ _ qq143)
   have qq145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq50) _ (HeckeWeil.Money.payLeaf 0 1733 qq52)
   have qq146 := HeckeWeil.Money.payLeft _ _ _ qq119 _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq145)
   let qq147 := HeckeWeil.Money.scale 3466 qq35
   let qq148 := qq106 + (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
     (Real.log 1) + (qq33 + (qq147 + HeckeWeil.Money.scale 0 qq36)))
   have qq149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq52) _ (HeckeWeil.Money.payLeaf 0 1733 qq50)
   have qq150 := HeckeWeil.Money.payLeft _ _ _ qq119 _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq149)
   have qq151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 1733 _ _ qq33 qq36 (@HeckeWeil.Money.payRight 1733 _ _ qq147 qq36 (HeckeWeil.Money.payLeaf 0 1733 qq36)))
   let qq152 := HeckeWeil.Money.scale 1733 qq50 + HeckeWeil.Money.scale 0 qq52
   let qq153 := qq49 + qq152
   have qq154 := HeckeWeil.Money.payLeft _ _ _ (qq153 + qq119) _ (HeckeWeil.Money.payRight _ _ _ qq106 _ qq151)
   have qq155 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq150) qq154
   have qq156 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq47) (HeckeWeil.Money.DB.evenPos _ 2 qq141)
   have qq157 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq156 (scale_pos q))
   have qq158 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq146) qq155 (HeckeWeil.Money.weakenEq _ _ qq157)
   have qq159 := HeckeWeil.Money.stepLL _ _ _ qq122 (HeckeWeil.Money.stepLL _ _ _ qq144 qq158)
   have qq160 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq112 qq115) qq159
   have qq161 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 58970934187398635718202819467925431045324800 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq162 := HeckeWeil.Money.payLeft _ _ _ (qq60 + (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq102 _ qq161)
   let qq163 := qq33 + (qq147 + HeckeWeil.Money.scale 1733 qq36)
   let qq164 := qq106 + (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq163)
   have qq165 := HeckeWeil.Money.payRight _ _ _ qq164 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq162)
   have qq166 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800 qq61
   have qq167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq166
   have qq168 := HeckeWeil.Money.payRight _ _ _ qq103 _ (HeckeWeil.Money.payRight _ _ _ qq60 _ qq167)
   have qq169 := HeckeWeil.Money.payRight _ _ _ qq164 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq168)
   let qq170 := qq102 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq171 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq59
   have qq172 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq171
   have qq173 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq172)
   have qq174 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have qq184 := fun (qq175 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq176 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq178 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq175 :);
     have qq179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq176 :); have qq183 := (fun (qq177 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have qq181 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq180 qq177 :);
     have qq182 := (HeckeWeil.Money.stepTT _ _ _ qq178 (HeckeWeil.Money.stepTT _ _ _ qq179 qq181) :); (HeckeWeil.Money.crash _ qq182 :) :); (HeckeWeil.Money.refuteLt _ _ qq183 :)
   have qq185 := HeckeWeil.Money.protectCut _ qq184 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq186 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq174 2) HeckeWeil.Money.DB.onePos qq185
   have qq187 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq188 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq189 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq188
   have qq190 := HeckeWeil.Money.NormLemma.tr _ _ _ qq189 (@HeckeWeil.Money.NormLemma.ti1' _)
   have qq191 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq190
   have qq192 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq191) (HeckeWeil.Money.NormLemma.rr qq57)
   have qq193 := HeckeWeil.Money.Translate.yes _ _ qq192 (Param.t_big qq1)
   have qq194 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq193
   have qq195 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq186 qq194)
   have qq196 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq165 qq169) (HeckeWeil.Money.payRight _ _ _ qq164 _ qq173) (HeckeWeil.Money.flipEq _ _ qq195)
   have qq197 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _ qq197
   have qq199 := HeckeWeil.Money.payRight _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq198)
   let qq200 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq59
   let qq201 := qq153 + (qq170 + (qq200 + (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   let qq202 := HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq163
   let qq203 := qq106 + qq202 + qq201
   have qq204 := HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 10000 qq203 (qq164 + qq201) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq201 _ qq199)
   have qq205 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 qq105 _ qq76 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _ _ qq93 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _)))
   let qq206 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq93
   let qq207 := qq206 + qq76 + qq202
   have qq208 := HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 6932 qq203 (qq207 + qq201) 1
     (HeckeWeil.Money.payLeft _ _ _ qq201 _ qq205)
   have qq209 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq204 qq208 HeckeWeil.Money.LogConst.upper
   have qq210 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq61) _ qq210
   have qq212 := HeckeWeil.Money.payRight _ _ _ qq170 _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq211)
   have qq213 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq212)
   have qq214 := HeckeWeil.Money.payRight _ _ _ qq153 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq170 qq61 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ qq63 qq200 qq61
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ qq62 _ qq61 qq166)))
   have qq215 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq213 (HeckeWeil.Money.payRight _ _ _ qq207 _ qq214) (@HeckeWeil.Money.DB.logPosLe _ qq57 (@Real.exp_pos _) qq193)
   let qq216 := qq200 + qq63
   have qq217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1733 1733 qq54)
   have qq218 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq216 _ qq217)
   have qq219 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (@HeckeWeil.Money.payRight 1733 qq76 _ qq206 qq43 (@HeckeWeil.Money.payLeft 1733 _ _ _ qq43 (@HeckeWeil.Money.payLeaf 1733 1733 qq43)))
   let qq220 := qq153 + (qq55 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq216)
   have qq221 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq137) qq140
   have qq222 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq207 _ qq218) (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq219) qq221
   have qq223 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq196 qq209) (HeckeWeil.Money.stepLL _ _ _ qq215 qq222)
   let qq224 := HeckeWeil.Money.scale 3466 qq43 + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq225 := qq206 + qq224
   have qq226 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log 1)
   have qq227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq226
   have qq228 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq227)
   have qq229 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log 1)) _ qq229
   have qq231 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq230)
   let qq232 := qq225 + (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log 1) + qq163)
   have qq233 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1 (qq225 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log 1) + qq163) + qq220) (qq232 + qq220) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq231)
   have qq234 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq235 := HeckeWeil.Money.payLeft _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq234)
   have qq236 := HeckeWeil.Money.payRight _ _ _ qq232 _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq235)
   have qq242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have qq246 := fun (qq237 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq238 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq240 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq237 :);
     have qq241 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
     (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq238 :); have qq245 := (fun (qq239 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have qq243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq242 qq239 :);
     have qq244 := (HeckeWeil.Money.stepTT _ _ _ qq240 (HeckeWeil.Money.stepTL _ _ _ qq241 qq243) :); (HeckeWeil.Money.crash _ qq244 :) :); (HeckeWeil.Money.refuteLe _ _ qq245 :)
   have qq247 := HeckeWeil.Money.protectCut _ qq246 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq248 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq174 1) HeckeWeil.Money.DB.onePos qq247
   have qq249 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq228) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq233 qq236) qq248
   have qq250 := HeckeWeil.Money.payRight _ _ _ qq153 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 qq56 _ qq216 _
     (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ _ qq55 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _)))
   have qq251 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067
     (Real.log 1)
   have qq252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq251
   have qq253 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq252)
   have qq254 := HeckeWeil.Money.payLeft _ _ _ (qq153 + (qq56 + qq216)) _ qq253
   have qq263 := fun (qq255 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq256 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq258 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq255 :);
     have qq259 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq256 :); have qq262 := (fun (qq257 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq260 := (HeckeWeil.Money.stepTL _ _ _ qq259
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq257) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq258 qq260) :) :); (HeckeWeil.Money.refuteLe _ _ qq262 :)
   have qq264 := HeckeWeil.Money.protectCut _ qq263 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq265 := HeckeWeil.Money.Bridge.cmpLt _ _ _ qq174 _ _ _ (HeckeWeil.Money.Bridge.right 1) qq186 qq264
   have qq266 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq232 _ qq250) qq254 qq265
   let qq267 := qq225 + (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq163)
   have qq268 := HeckeWeil.Money.payRight _ _ _ qq267 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq65 _ qq153 qq59 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq64 qq216 qq56 qq59
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq60 qq200 qq63 qq59 qq171)))
   have qq269 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq49 _ qq152 qq46 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ _ qq46
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq46)))
   let qq271 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq57)
   have qq274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq271) _ (HeckeWeil.Money.payLeaf 0 1 qq58)
   have qq275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq274
   have qq276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq58) _ (HeckeWeil.Money.payLeaf 1 1 qq271)
   have qq277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq276
   have qq282 := fun (qq270 : qq271 = qq58) (qq272 : qq271 ≤ qq41) => have qq278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq275 qq277 (HeckeWeil.Money.flipEq _ _ qq270) :); have qq281 := (fun (qq273 : qq41 < qq58) =>
     have qq279 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq271 qq41 qq277 (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq272) (@HeckeWeil.Money.payLt 0 _ _ _ qq41 qq58
     (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq275 qq273) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq278 qq279) :) :); (HeckeWeil.Money.refuteLt _ _ qq281 :)
   have qq283 := HeckeWeil.Money.NormLemma.ticomm qq57 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq284 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq285 := HeckeWeil.Money.DB.logPosLe _ _ qq133 (HeckeWeil.Money.flipEq _ _ qq136)
   have qq286 := HeckeWeil.Money.protectCut _ qq282 (HeckeWeil.Money.DB.rpLog _ _ _ qq283 qq284) qq285
   have qq287 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq58) _ _ _ (HeckeWeil.Money.Bridge.right qq41) (HeckeWeil.Money.DB.mulPP _ _ qq186 qq194) qq286
   have qq288 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq268 (HeckeWeil.Money.payRight _ _ _ qq267 _ qq269) qq287
   have qq289 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
   have qq290 := HeckeWeil.Money.payLeft _ _ _ qq224 _ (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq289)
   let qq291 := HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq163
   let qq292 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq46 + HeckeWeil.Money.scale 1733 qq48 + qq152
   let qq293 := qq292 + qq65
   have qq294 := HeckeWeil.Money.payLeft _ _ _ qq293 _ (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq290)
   have qq295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ _ qq46 qq269) qq294
   have qq296 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 7548279575987025371929960891894455173801574400
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _ qq296
   have qq298 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq297)
   let qq299 := qq267 + qq293
   have qq300 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 qq299 (qq225 + qq291 + qq293) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq293 _ qq298)
   have qq301 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq295 (HeckeWeil.Money.payNeg _ _ _ _ qq300)
   let qq302 := qq153 + qq65
   let qq303 := qq46 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq304 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (qq94 + qq224 + qq291 + qq302) qq299 qq303 qq301
   have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1) _
     (HeckeWeil.Money.payLeaf 0 173300 qq41)
   have qq306 := HeckeWeil.Money.payLeft _ _ _ qq291 _ (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq305)
   have qq307 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq304 (HeckeWeil.Money.payLeft _ _ _ qq302 _ qq306) (@HeckeWeil.Money.Bridge.tangent _ qq41 qq46 (HeckeWeil.Money.Bridge.right qq41) 128 (@HeckeWeil.Money.Bridge.pay _ qq58 qq59
     (HeckeWeil.Money.Bridge.right qq58) _ qq41 qq46 (HeckeWeil.Money.Bridge.right qq41) (HeckeWeil.Money.DB.mulPP _ _ qq186 qq194) qq286))
   let qq308 := qq42 + qq224
   have qq309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 1733 qq37 _ qq33 qq35 (@HeckeWeil.Money.payLeft 1733 _ qq147 _ qq35 (HeckeWeil.Money.payLeaf 1733 1733 qq35)))
   have qq310 := HeckeWeil.Money.payLeft _ _ _ qq302 _ (HeckeWeil.Money.payRight _ _ _ qq308 _ qq309)
   have qq311 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 1733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _ qq311
   have qq313 := HeckeWeil.Money.payRight _ _ _ qq308 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq312)
   let qq314 := qq308 + qq39
   have qq315 := HeckeWeil.Money.payScale 1733 1 (qq308 + (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq38) + qq302)
     (qq314 + qq302) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq302 _ qq313)
   have qq316 := HeckeWeil.Money.payRight _ _ _ qq314 _ (@HeckeWeil.Money.payLeft 1733 qq153 _ qq65 qq52 (@HeckeWeil.Money.payRight 1733 qq152 _ qq49 qq52 (@HeckeWeil.Money.payRight 1733 _ qq53 _ qq52
     (HeckeWeil.Money.payLeaf 0 1733 qq52))))
   let qq318 := ParamV.P u * qq4
   let qq319 := qq41 * qq318
   let qq320 := qq30 * qq319
   let qq321 := HeckeWeil.Money.NormLemma.qp 99 0 * qq320
   let qq323 := qq6 + qq321
   let qq329 := HeckeWeil.Money.scale 2 qq51
   let qq330 := HeckeWeil.Money.scale 2 qq323
   let qq331 := HeckeWeil.Money.scale 2 qq34 + qq329
   let qq332 := qq330 + qq331
   let qq333 := HeckeWeil.Money.scale 2 qq6
   let qq334 := HeckeWeil.Money.scale 200 qq320
   have qq335 := HeckeWeil.Money.payRight _ _ _ qq334 _ (HeckeWeil.Money.payLeaf 0 2 qq321)
   have qq336 := HeckeWeil.Money.payLeft _ _ _ qq332 _ (HeckeWeil.Money.payRight _ _ _ qq333 _ qq335)
   let qq337 := HeckeWeil.Money.scale 0 qq321
   let qq338 := qq333 + (qq334 + qq337) + qq332
   let qq339 := HeckeWeil.Money.scale 2 qq321
   let qq340 := qq333 + (qq334 + qq339)
   have qq341 := HeckeWeil.Money.payScale 2 1 qq338 (qq340 + qq332) qq321 qq336
   have qq342 := HeckeWeil.Money.payLeft _ _ _ qq332 _ (@HeckeWeil.Money.payRight 200 _ _ qq333 qq320 (@HeckeWeil.Money.payLeft 200 qq334 _ qq337 qq320 (@HeckeWeil.Money.payLeaf 200 200 qq320)))
   let qq343 := HeckeWeil.Money.scale 400 qq320
   have qq344 := HeckeWeil.Money.payScale 2 100 qq338 (qq333 + (qq343 + qq337) + qq332) qq320 qq342
   have qq346 := HeckeWeil.Money.payLeft _ _ _ (qq343 + qq337) _ (HeckeWeil.Money.payLeaf 2 2 qq6)
   have qq347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq323 + qq331) _ qq346
   have qq348 := HeckeWeil.Money.payRight _ _ _ qq343 _ (HeckeWeil.Money.payLeaf 0 2 qq321)
   have qq349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq6) _ qq348
   have qq350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq323 + qq331) _ qq349
   let qq352 := qq343 + qq339
   have qq353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq323) _ (@HeckeWeil.Money.payLeft 2 _ _ qq329 qq34 (@HeckeWeil.Money.payLeaf 0 2 qq34))
   have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq6 + qq352) _ qq353
   let qq357 := qq333 + qq352
   have qq358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq34) _ (HeckeWeil.Money.payLeaf 2 2 qq51)
   have qq359 := HeckeWeil.Money.payRight _ _ _ qq357 _ (HeckeWeil.Money.payRight _ _ _ qq330 _ qq358)
   let qq361 := HeckeWeil.Money.scale 4 qq51
   have qq362 := HeckeWeil.Money.payLeft _ _ _ qq361 _ (HeckeWeil.Money.payLeaf 0 1 qq34)
   have qq363 := HeckeWeil.Money.payRight _ _ _ qq357 _ (HeckeWeil.Money.payRight _ _ _ qq330 _ qq362)
   let qq365 := qq330 + (HeckeWeil.Money.scale 1 qq34 + qq361)
   have qq366 := HeckeWeil.Money.payLeft _ _ _ qq365 _ (@HeckeWeil.Money.payRight 200 _ qq352 qq333 qq320 (@HeckeWeil.Money.payLeft 200 qq334 qq343 qq339 qq320 (@HeckeWeil.Money.payLeaf 200 200 qq320)))
   let qq368 := qq330 + (HeckeWeil.Money.scale 1 qq34 + qq329)
   have qq369 := HeckeWeil.Money.payScale 1 2 (qq340 + qq368) (qq340 + qq365) qq51 (@HeckeWeil.Money.payRight 2 _ qq365 qq340 qq51 (@HeckeWeil.Money.payRight 2 _ _ qq330 qq51 (@HeckeWeil.Money.payRight 2 qq329 qq361 _ qq51
     (HeckeWeil.Money.payLeaf 2 2 qq51))))
   have qq370 := HeckeWeil.Money.payRight _ _ _ qq340 _ (@HeckeWeil.Money.payRight 1 _ qq331 qq330 qq34 (@HeckeWeil.Money.payLeft 1 _ _ qq329 qq34 (@HeckeWeil.Money.payLeaf 1 1 qq34)))
   have qq375 := fun (qq317 : HeckeWeil.Money.scale 1 qq321 = HeckeWeil.Money.scale 100 qq320) (qq322 : qq323 = qq323) (qq324 : qq34 < qq323) (qq325 : qq6 ≤ qq51) (qq326 : 0 < qq34) (qq327 : qq320 ≤ 0) =>
     have qq345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq341 qq344 (@HeckeWeil.Money.weakenEq _ _ qq317) :); have qq351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq332 _ qq323
     (@HeckeWeil.Money.payLeft 2 _ qq330 qq331 qq323 (@HeckeWeil.Money.payLeaf 0 2 qq323))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq347 qq350) (HeckeWeil.Money.weakenEq _ _ qq322) :); have qq355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq354
     (@HeckeWeil.Money.payRight 2 _ _ _ qq323 (@HeckeWeil.Money.payLeft 2 _ qq330 _ qq323 (@HeckeWeil.Money.payLeaf 0 2 qq323))) qq324 :); have qq356 := (HeckeWeil.Money.stepLT _ _ _ qq345 (HeckeWeil.Money.stepLT _ _ _ qq351 qq355) :);
     have qq360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ qq6 (@HeckeWeil.Money.payLeft 2 qq333 _ qq352 qq6 (HeckeWeil.Money.payLeaf 2 2 qq6))) qq359 qq325 :); have qq364 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 1 _) qq363 qq326 :); have qq367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq366 (@HeckeWeil.Money.payZero 200 _) qq327 :); have qq374 := (fun (qq328 : qq329 < qq34) =>
     have qq371 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq369 qq370 qq328 :); have qq372 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq360 qq364) (HeckeWeil.Money.stepLT _ _ _ qq367 qq371) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepTT _ _ _ qq356 qq372) :) :); (HeckeWeil.Money.refuteLt _ _ qq374 :)
   have qq376 := HeckeWeil.Money.NormLemma.ticomm qq4 (ParamV.P u)
   have qq377 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq376 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq41 qq41 _ _ (@HeckeWeil.Money.NormLemma.rr qq41) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm qq41 _))
   have qq378 := HeckeWeil.Money.NormLemma.tr _ _ _ qq377 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq318 _) (@HeckeWeil.Money.NormLemma.tiass _ qq41 qq318))
   have qq379 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq378 (HeckeWeil.Money.NormLemma.rr qq30)
   have qq380 := HeckeWeil.Money.NormLemma.tr _ _ _ qq379 (@HeckeWeil.Money.NormLemma.tr _ _ qq321 (@HeckeWeil.Money.NormLemma.tiass _ qq319 qq30) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq320 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm qq319 qq30)))
   have qq381 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) qq380
   have qq382 := HeckeWeil.Money.NormLemma.ticomm qq4 ((ParamV.P u)⁻¹)
   have qq383 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv qq4 (ParamV.P u)) qq382
   have qq384 := HeckeWeil.Money.Translate.r_le qq31 _ _ _ qq381 qq383
   have qq386 := HeckeWeil.Money.Translate.rdiv qq4 (ParamV.P u ^ 2 :)
   have qq387 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have qq388 := HeckeWeil.Money.NormLemma.tr _ _ _ qq387 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1)
   have qq389 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2) qq388
   have qq390 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq389)
   have qq391 := HeckeWeil.Money.NormLemma.tr _ _ _ qq390 (HeckeWeil.Money.NormLemma.ticomm qq4 (qq47⁻¹))
   have qq392 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (HeckeWeil.Money.NormLemma.tr _ _ _ qq386 qq391)
   have qq393 := HeckeWeil.Money.Translate.yes _ _ qq392 (meshV u q)
   let qq396 := qq41⁻¹
   let qq397 := Real.log (Nat.cast (Nat.card α))
   let qq398 := qq396 * qq397
   let qq399 := qq398 ^ 4
   let qq400 := (ParamV.P u ^ 6)⁻¹ * qq399
   let qq401 := Real.log qq400
   let qq402 := Real.log (ParamV.P u ^ 6)⁻¹
   let qq403 := Real.log qq399
   let qq404 := HeckeWeil.Money.NormLemma.qp 999999 0 * qq400
   let qq405 := Real.log qq404
   let qq406 := HeckeWeil.Money.NormLemma.qp 99 0 * qq41
   let qq407 := qq406 ^ HeckeWeil.Money.NormLemma.qp 0 999
   let qq408 := qq407 * qq41
   let qq409 := Real.log qq408
   let qq410 := Real.log qq407
   let qq411 := Real.log qq398
   let qq412 := Real.log qq396
   let qq413 := Real.log qq397
   let qq414 := qq30 ^ 2
   let qq415 := Real.log qq414
   let qq416 := Real.log qq406
   let qq417 := Real.log qq321
   let qq418 := Real.log qq320
   let qq419 := Real.log qq319
   let qq420 := Real.log qq318
   let qq421 := Real.log qq30
   let qq422 := qq32 + qq36
   let qq423 := HeckeWeil.Money.scale 4 qq411
   let qq424 := Real.log (ParamV.P u ^ 6)
   let qq425 := HeckeWeil.Money.scale 2 qq421
   let qq426 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq417
   have qq478 := fun (qq473 : 0 < qq319) (qq474 : 0 ≤ qq318) => have qq477 := (fun (qq475 : qq41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq475 qq474) qq473 :); (HeckeWeil.Money.refuteLe _ _ qq477 :)
   have qq484 := fun (qq479 : 0 < qq320) (qq480 : 0 ≤ qq30) => have qq483 := (fun (qq481 : qq319 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq480 qq481) qq479 :); (HeckeWeil.Money.refuteLe _ _ qq483 :)
   have qq490 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq491 := HeckeWeil.Money.payLeft _ _ _ qq216 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq490)
   have qq492 := HeckeWeil.Money.payRight _ _ _ (qq225 + qq202) _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq491)
   have qq493 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067
     (Real.log 1)
   have qq494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq493
   have qq495 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq494)
   let qq496 := qq55 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq497 := HeckeWeil.Money.payLeft _ _ _ (qq153 + (qq496 + qq216)) _ qq495
   have qq503 := fun (qq498 : 0 < qq58) (qq499 : 0 ≤ qq57) => have qq502 := (fun (qq500 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq500 qq499) qq498 :);
     (HeckeWeil.Money.refuteLe _ _ qq502 :)
   let qq507 := qq225 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1) + qq163)
   have qq508 := HeckeWeil.Money.payRight _ _ _ qq507 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq153 qq59 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq64 qq216 qq496 qq59
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq60 qq200 qq63 qq59 qq171)))
   let qq509 := qq496 + qq64
   have qq510 := HeckeWeil.Money.payLeft _ _ _ qq509 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq49 _ qq152 qq46 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ _ qq46
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq46)))
   have qq512 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log 1)
   have qq513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq512
   have qq514 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq513)
   let qq515 := qq292 + qq509
   have qq516 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _ qq229
   have qq517 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq516)
   have qq518 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1 (qq225 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq163) + qq515)
     (qq267 + qq515) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq515 _ qq517)
   have qq519 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq520 := HeckeWeil.Money.payLeft _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq519)
   have qq521 := HeckeWeil.Money.payRight _ _ _ qq267 _ (HeckeWeil.Money.payRight _ _ _ qq292 _ qq520)
   have qq528 := fun (qq523 : qq426 < qq35) (qq524 : 0 < qq34) => have qq527 := (fun (qq525 : qq34 ≤ qq339) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq34 qq35 (HeckeWeil.Money.Bridge.right qq34) _ qq339 qq426
     (@HeckeWeil.Money.Bridge.dyadic _ qq321 qq417 (@HeckeWeil.Money.Bridge.right qq321) 1) qq524 qq525) qq523 :); (HeckeWeil.Money.refuteLe _ _ qq527 :)
   have qq533 := fun (qq529 : 0 < qq404) => have qq532 := (fun (qq530 : qq400 ≤ 0) => have qq531 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 999999 0 qq400) qq530 :); (HeckeWeil.Money.absurdLe _ _ qq531 qq529 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq532 :)
   have qq539 := fun (qq534 : 0 < qq320) (qq535 : 0 ≤ qq319) => have qq538 := (fun (qq536 : qq30 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq536 qq535) qq534 :); (HeckeWeil.Money.refuteLe _ _ qq538 :)
   have qq552 := fun (qq547 : 0 ≤ qq319) (qq548 : 0 < qq318) => have qq551 := (fun (qq549 : qq41 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq549 qq548) qq547 :); (HeckeWeil.Money.refuteLt _ _ qq551 :)
   have qq566 := fun (qq394 : qq271 = qq58 → 0 < qq41 → qq41 ≤ qq271 → 0 < qq58) (qq395 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq303 ≤ qq41 → Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → qq59 ≤ qq46 → Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → qq59 = Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq61 → qq401 = qq402 + qq403 → qq405 = Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0) + qq401 → qq409 = qq410 + qq46 → qq411 = qq412 + qq413 → qq415 ≤ qq405 → HeckeWeil.Money.scale 1000 qq410 = HeckeWeil.Money.scale 1 qq416 → qq413 ≤ qq409 → qq416 = Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) + qq46 → qq417 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq418 → qq419 = qq46 + qq420 → qq418 = qq421 + qq419 → qq35 = qq422 → qq420 = qq43 + qq36 → qq54 ≤ qq43 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq61 → HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0) → Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0) → HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq54 = HeckeWeil.Money.scale 100 qq41 → qq403 = qq423 → qq412 = -qq46 → qq402 = -qq424 → qq424 = HeckeWeil.Money.scale 6 qq43 → qq415 = qq425 → qq32 = -qq43 → qq426 < qq35)
     (qq427 : qq323 = qq323 → qq34 < qq323 → qq6 ≤ qq51 → qq339 < qq34 → qq34 ≤ qq329) (qq428 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq429 : qq58 ≤ qq41) (qq430 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (qq431 : qq52 = qq50 + qq36) (qq432 : qq35 = qq422) (qq433 : qq420 = qq43 + qq36) (qq434 : 0 < qq34) (qq435 : 0 < qq318) (qq436 : qq54 ≤ qq43)
     (qq437 : qq41 ≤ qq271) (qq438 : qq271 = qq58) (qq439 : 0 ≤ qq318) (qq440 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq61) (qq441 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq442 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq443 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (qq444 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq445 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq446 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (qq447 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) (qq448 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq449 : Real.log 1 = 0) (qq450 : 0 ≤ qq57) (qq451 : qq41 ≤ qq397) (qq452 : qq397 ≤ qq408) (qq453 : qq414 ≤ qq404) (qq454 : qq6 ≤ qq51) (qq455 : qq34 < qq323)
     (qq456 : 0 ≤ qq30) (qq457 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq458 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq459 : qq54 = HeckeWeil.Money.scale 100 qq41) (qq460 : qq403 = qq423) (qq461 : qq412 = -qq46) (qq462 : qq402 = -qq424) (qq463 : qq424 = HeckeWeil.Money.scale 6 qq43) (qq464 : qq415 = qq425) (qq465 : qq50 = -qq48)
     (qq466 : qq48 = HeckeWeil.Money.scale 2 qq43) (qq467 : qq323 = qq323) (qq468 : qq32 = -qq43) => have qq470 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq32 qq67 qq71
     (@HeckeWeil.Money.flipEq qq32 _ qq468)) (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq48 qq78 qq81 (@HeckeWeil.Money.flipEq qq48 _ qq466))) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1733 _ _ _ qq50 _ qq86
     (HeckeWeil.Money.payNeg _ _ _ _ qq88) (@HeckeWeil.Money.weakenEq qq50 _ qq465)) (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq54 qq96 (HeckeWeil.Money.payRight _ _ _ qq95 _ qq97) (@HeckeWeil.Money.flipEq qq54 _ qq459))) :);
     have qq471 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _) qq121
     (@HeckeWeil.Money.flipEq _ _ qq449)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1733 _ _ _ qq422 qq35 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq125 qq129) qq132 (@HeckeWeil.Money.flipEq qq35 qq422 qq432))
     (@HeckeWeil.Money.payLe 1733 _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq148 _ qq146) qq155 (@HeckeWeil.Money.weakenEq qq52 _ qq431))) :); have qq472 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ qq108 _ _ _ qq109 qq111 (@HeckeWeil.Money.flipEq _ _ qq458)) (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ qq108 _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq110) qq114 (@HeckeWeil.Money.flipEq _ _ qq457))) qq471 :); have qq522 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq515 _ qq514)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq518 qq521) qq428 :); have qq565 := (fun (qq469 : 0 < qq320) => have qq485 := (HeckeWeil.Money.protectCut _ qq478 (HeckeWeil.Money.protectCut _ qq484 qq469 qq456) qq439 :);
     have qq486 := (HeckeWeil.Money.DB.mulLogP _ _ (qq394 qq438 qq485 qq437) :); have qq487 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq165 qq169) (HeckeWeil.Money.payRight _ _ _ qq164 _ qq173)
     (HeckeWeil.Money.flipEq _ _ qq486) :); have qq488 := (HeckeWeil.Money.stepLT _ _ _ qq487
     (@HeckeWeil.Money.payLt 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286399 _ qq203 _ _ _ qq204 qq208 qq448) :);
     have qq489 := (HeckeWeil.Money.stepTL _ _ _ qq488 (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ _ _ _ qq61 qq213 (HeckeWeil.Money.payRight _ _ _ qq207 _ qq214) qq440)
     (@HeckeWeil.Money.payLe 1733 _ _ _ qq54 qq43 (HeckeWeil.Money.payRight _ _ _ qq207 _ qq218) (HeckeWeil.Money.payLeft _ _ _ qq220 _ qq219) qq436)) :); have qq504 := (HeckeWeil.Money.protectCut _ qq503 (qq394 qq438 qq485 qq437) qq450 :);
     have qq505 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq174 _ _ _ (HeckeWeil.Money.Bridge.right 1) qq504 qq430 :); have qq506 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq492 qq497 qq505 :);
     have qq511 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq508 (HeckeWeil.Money.payRight _ _ _ qq507 _ qq510) (@HeckeWeil.Money.Bridge.cmpLe _ qq58 qq59 (HeckeWeil.Money.Bridge.right qq58) _ qq41 qq46 (HeckeWeil.Money.Bridge.right qq41)
     (qq394 qq438 qq485 qq437) qq429) :); have qq540 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq484 qq469 qq456) :); have qq541 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ qq539 qq469 qq540) :);
     have qq542 := (HeckeWeil.Money.protectCut _ qq533 (HeckeWeil.Money.stepTL _ _ _ qq541 qq453) :); have qq543 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ qq541 qq453) :); have qq544 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepTL _ _ _ qq485 qq451) qq452 :); have qq545 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq41) qq485 :); have qq546 := (HeckeWeil.Money.DB.mulPP _ _ qq545
     (HeckeWeil.Money.stepTL _ _ _ qq485 qq451) :); have qq553 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 qq41) (HeckeWeil.Money.protectCut _ qq552 qq540 qq435) :); have qq554 := (HeckeWeil.Money.DB.logPosLe _ _
     (HeckeWeil.Money.stepTL _ _ _ qq485 qq451) qq452 :); have qq555 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq41) qq485 :); have qq556 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.scaleSame 99 0 qq320) qq469 :); have qq557 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq484 qq469 qq456) :); have qq558 := (qq395 (@HeckeWeil.Money.Bridge.tangent _ qq41 qq46
     (HeckeWeil.Money.Bridge.right qq41) 128 qq485) qq428 (@HeckeWeil.Money.Bridge.cmpLe _ qq58 qq59 (HeckeWeil.Money.Bridge.right qq58) _ qq41 qq46 (HeckeWeil.Money.Bridge.right qq41) (qq394 qq438 qq485 qq437) qq429) qq505 qq486
     (HeckeWeil.Money.DB.mulLogP _ _ qq542) qq543 (HeckeWeil.Money.DB.mulLogP _ _ qq544) (HeckeWeil.Money.DB.mulLogP _ _ qq546) (HeckeWeil.Money.DB.logPosLe _ _ qq541 qq453) (HeckeWeil.Money.DB.rpQ _ 0 999 qq553) qq554
     (HeckeWeil.Money.DB.mulLogP _ _ qq555) (HeckeWeil.Money.DB.mulLogP _ _ qq556) qq557
     (HeckeWeil.Money.DB.mulLogP _ _ qq469) qq432 qq433 qq436 qq440 qq441 qq442 qq443 qq444 qq445 qq446 qq447 qq448 qq449 qq457 qq458 qq459 qq460 qq461 qq462 qq463 qq464 qq468 :); have qq559 := (qq427 qq467 qq455 qq454
     (HeckeWeil.Money.protectCut _ qq528 qq558 qq434) :); have qq560 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq34) _ qq329 _ (@HeckeWeil.Money.Bridge.dyadic _ qq51 qq52
     (@HeckeWeil.Money.Bridge.right qq51) 1) qq434 qq559 :); have qq561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq310 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq315 qq316) qq560 :); have qq562 := (HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 173300 qq299 _ _ _ qq41 qq304 (HeckeWeil.Money.payLeft _ _ _ qq302 _ qq306) (@HeckeWeil.Money.Bridge.tangent _ qq41 qq46 (HeckeWeil.Money.Bridge.right qq41) 128 qq485)) qq561 :);
     have qq563 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq506 qq511) (HeckeWeil.Money.stepTL _ _ _ qq522 qq562) :); have qq564 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq470 qq472)
     (HeckeWeil.Money.stepTT _ _ _ qq489 qq563) :); (HeckeWeil.Money.crash _ qq564 :) :); (HeckeWeil.Money.refuteLt _ _ qq565 :)
   have qq571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq58) _ (HeckeWeil.Money.payLeaf 0 1 qq271)
   have qq572 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq571
   have qq573 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq271) _ (HeckeWeil.Money.payLeaf 1 1 qq58)
   have qq574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq573
   have qq580 := fun (qq567 : qq271 = qq58) (qq568 : 0 < qq41) (qq569 : qq41 ≤ qq271) => have qq575 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq572 qq574 (HeckeWeil.Money.weakenEq _ _ qq567) :); have qq576 := (HeckeWeil.Money.stepLT _ _ _ qq575
     (@HeckeWeil.Money.payLt 0 _ _ _ _ qq41 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq568) :); have qq579 := (fun (qq570 : qq58 ≤ 0) =>
     have qq577 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq58 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq58 qq573) (@HeckeWeil.Money.payZero 1 _) qq570) (@HeckeWeil.Money.payLe 1 _ _ _ qq41 qq271
     (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq572 qq569) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq576 qq577) :) :); (HeckeWeil.Money.refuteLe _ _ qq579 :)
   let qq620 := HeckeWeil.Money.scale 3549184000 qq35 + HeckeWeil.Money.scale 3549184000 qq36
   let qq621 := HeckeWeil.Money.scale 3549184000 qq32 + qq620
   let qq622 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq621
   let qq623 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1 + HeckeWeil.Money.scale 354918400000 qq41
   have qq624 := HeckeWeil.Money.payLeaf 10647552000 3549184000 qq43
   have qq625 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq624
   have qq626 := HeckeWeil.Money.payLeft _ _ _ qq622 _ (HeckeWeil.Money.payRight _ _ _ qq623 _ qq625)
   let qq627 := HeckeWeil.Money.scale 3549184000 qq420
   let qq628 := HeckeWeil.Money.scale 120772473215792405950879374270311282780832288768000 qq46 + qq627
   let qq629 := HeckeWeil.Money.scale 3549184000 qq419
   let qq630 := HeckeWeil.Money.scale 3549184000 qq418
   let qq631 := HeckeWeil.Money.scale 3549184000 qq421
   let qq632 := qq629 + (qq630 + qq631)
   let qq633 := qq628 + qq632
   let qq634 := HeckeWeil.Money.scale 3549184000 qq417
   let qq635 := qq634 + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq636 := HeckeWeil.Money.scale 1774592000 qq424 + HeckeWeil.Money.scale 1774592000 qq402
   let qq637 := HeckeWeil.Money.scale 1774592000 qq415 + qq636
   let qq638 := qq635 + qq637
   let qq639 := qq633 + qq638
   let qq640 := HeckeWeil.Money.scale 7098368000 qq412
   let qq641 := HeckeWeil.Money.scale 7098368000 qq411
   let qq642 := HeckeWeil.Money.scale 1774592000 qq401
   let qq643 := qq641 + (HeckeWeil.Money.scale 1774592000 qq403 + qq642)
   let qq644 := qq640 + HeckeWeil.Money.scale 7098368000 qq413 + qq643
   let qq645 := HeckeWeil.Money.scale 1774592000 qq405
   let qq646 := HeckeWeil.Money.scale 7098368 qq416
   let qq647 := HeckeWeil.Money.scale 7098368000 qq410
   let qq648 := HeckeWeil.Money.scale 7098368000 qq409
   let qq649 := qq647 + qq648
   let qq650 := qq646 + qq649
   let qq651 := qq645 + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + qq650
   let qq652 := qq644 + qq651
   let qq653 := HeckeWeil.Money.scale 3549184000 qq54
   let qq654 := HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 qq59
   let qq655 := HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 qq61
   let qq656 := qq655 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq657 := qq654 + qq656
   let qq658 := qq653 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq657
   let qq659 := qq658 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let qq660 := qq652 + qq659
   have qq661 := HeckeWeil.Money.payLeft _ _ _ qq660 _ (HeckeWeil.Money.payLeft _ _ _ qq639 _ qq626)
   let qq662 := qq623 + (HeckeWeil.Money.scale 14196736000 qq43 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq663 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq32
   have qq664 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1)) _
     (HeckeWeil.Money.payLeft _ _ _ qq620 _ qq663)
   have qq665 := HeckeWeil.Money.payLeft _ _ _ qq639 _ (HeckeWeil.Money.payRight _ _ _ qq662 _ qq664)
   have qq667 := HeckeWeil.Money.payRight _ _ _ qq628 _ (@HeckeWeil.Money.payRight 3549184000 _ _ qq629 qq421 (@HeckeWeil.Money.payRight 3549184000 _ qq631 qq630 qq421 (@HeckeWeil.Money.payLeaf 0 3549184000 qq421)))
   let qq668 := HeckeWeil.Money.scale 7098368000 qq32 + qq620
   let qq669 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq668
   let qq670 := qq662 + qq669
   have qq671 := HeckeWeil.Money.payRight _ _ _ qq670 _ (HeckeWeil.Money.payLeft _ _ _ qq638 _ qq667)
   let qq672 := qq629 + (qq630 + HeckeWeil.Money.scale 0 qq421)
   let qq673 := qq628 + qq672
   have qq674 := HeckeWeil.Money.payScale 1774592000 2 (qq670 + (qq673 + qq638) + qq660) (qq670 + qq639 + qq660) qq421 (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq671)
   have qq675 := HeckeWeil.Money.payRight _ _ _ qq673 _ (@HeckeWeil.Money.payRight 1774592000 qq637 _ qq635 qq415 (@HeckeWeil.Money.payLeft 1774592000 _ _ qq636 qq415 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq415)))
   have qq676 := HeckeWeil.Money.payLeft _ _ _ qq660 _ (HeckeWeil.Money.payRight _ _ _ qq670 _ qq675)
   have qq678 := HeckeWeil.Money.payLeaf 3549184000 10647552000 qq43
   have qq679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq678
   have qq680 := HeckeWeil.Money.payLeft _ _ _ qq669 _ (HeckeWeil.Money.payRight _ _ _ qq623 _ qq679)
   let qq681 := HeckeWeil.Money.scale 3549184000 qq415
   let qq682 := qq681 + qq636
   let qq683 := qq673 + (qq635 + qq682)
   have qq684 := HeckeWeil.Money.payLeft _ _ _ qq660 _ (HeckeWeil.Money.payLeft _ _ _ qq683 _ qq680)
   let qq685 := HeckeWeil.Money.scale 3549184000 qq43 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq686 := qq623 + qq685 + qq669
   have qq687 := HeckeWeil.Money.payScale 1774592000 6 (qq686 + qq683 + qq660) (qq670 + qq683 + qq660) qq43 qq684
   have qq688 := HeckeWeil.Money.payRight _ _ _ qq635 _ (@HeckeWeil.Money.payRight 1774592000 qq636 _ qq681 qq424 (@HeckeWeil.Money.payLeft 1774592000 _ _ _ qq424 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq424)))
   have qq689 := HeckeWeil.Money.payRight _ _ _ qq686 _ (HeckeWeil.Money.payRight _ _ _ qq673 _ qq688)
   have qq691 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 qq424) _ (HeckeWeil.Money.payLeaf 0 1774592000 qq402)
   have qq692 := HeckeWeil.Money.payRight _ _ _ qq635 _ (HeckeWeil.Money.payRight _ _ _ qq681 _ qq691)
   have qq693 := HeckeWeil.Money.payRight _ _ _ qq686 _ (HeckeWeil.Money.payRight _ _ _ qq673 _ qq692)
   have qq694 := HeckeWeil.Money.payLeaf 1774592000 1774592000 qq424
   have qq695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq402) _ qq694
   have qq696 := HeckeWeil.Money.payRight _ _ _ qq635 _ (HeckeWeil.Money.payRight _ _ _ qq681 _ qq695)
   have qq697 := HeckeWeil.Money.payRight _ _ _ qq686 _ (HeckeWeil.Money.payRight _ _ _ qq673 _ qq696)
   have qq698 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq697)
   have qq701 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368000 qq413) _ (HeckeWeil.Money.payLeaf 0 7098368000 qq412)
   have qq702 := HeckeWeil.Money.payLeft _ _ _ qq651 _ (HeckeWeil.Money.payLeft _ _ _ qq643 _ qq701)
   let qq703 := qq681 + (HeckeWeil.Money.scale 1774592000 qq424 + HeckeWeil.Money.scale 0 qq402)
   let qq704 := qq635 + qq703
   have qq705 := HeckeWeil.Money.payRight _ _ _ (qq686 + (qq673 + qq704)) _ (HeckeWeil.Money.payLeft _ _ _ qq659 _ qq702)
   have qq706 := HeckeWeil.Money.payLeft _ _ _ qq704 _ (@HeckeWeil.Money.payLeft 7098368000 _ qq628 qq672 qq46 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq627 qq46
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 7098368000 qq46)))
   let qq707 := HeckeWeil.Money.scale 0 qq412 + HeckeWeil.Money.scale 7098368000 qq413
   have qq708 := HeckeWeil.Money.payLeft _ _ _ (qq707 + qq643 + qq651 + qq659) _ (HeckeWeil.Money.payRight _ _ _ qq686 _ qq706)
   have qq710 := HeckeWeil.Money.payRight _ _ _ qq707 _ (@HeckeWeil.Money.payRight 1774592000 _ _ qq641 qq403 (@HeckeWeil.Money.payLeft 1774592000 _ _ qq642 qq403 (@HeckeWeil.Money.payLeaf 0 1774592000 qq403)))
   have qq711 := HeckeWeil.Money.payLeft _ _ _ qq659 _ (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq710)
   let qq712 := HeckeWeil.Money.scale 120772473215792405950879374270311282780825190400000 qq46
   let qq713 := qq712 + qq627 + qq672
   let qq714 := qq713 + qq704
   let qq715 := qq686 + qq714
   have qq716 := HeckeWeil.Money.payLeaf 7098368000 7098368000 qq411
   let qq717 := HeckeWeil.Money.scale 0 qq403 + qq642
   have qq718 := HeckeWeil.Money.payRight _ _ _ qq707 _ (HeckeWeil.Money.payLeft _ _ _ qq717 _ qq716)
   have qq719 := HeckeWeil.Money.payLeft _ _ _ qq659 _ (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq718)
   let qq720 := qq641 + qq717
   let qq721 := qq707 + (HeckeWeil.Money.scale 14196736000 qq411 + qq717)
   let qq722 := qq721 + qq651
   let qq723 := qq722 + qq659
   let qq724 := qq715 + qq723
   have qq725 := HeckeWeil.Money.payScale 1774592000 4 (qq715 + (qq707 + qq720 + qq651 + qq659)) qq724 qq411 (HeckeWeil.Money.payRight _ _ _ qq715 _ qq719)
   have qq727 := HeckeWeil.Money.payLeft _ _ _ qq669 _ (@HeckeWeil.Money.payLeft 354918400000 _ qq623 qq685 qq41 (@HeckeWeil.Money.payRight 354918400000 qq93 _ _ qq41 (@HeckeWeil.Money.payLeaf 0 354918400000 qq41)))
   have qq728 := HeckeWeil.Money.payLeft _ _ _ qq723 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq727)
   let qq729 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1 + qq93
   let qq730 := qq729 + qq685 + qq669 + qq714
   have qq731 := HeckeWeil.Money.payScale 3549184000 100 (qq730 + qq723) qq724 qq41 qq728
   have qq732 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq54
   have qq733 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq732
   have qq734 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq657 _ qq733)
   have qq735 := HeckeWeil.Money.payRight _ _ _ qq730 _ (HeckeWeil.Money.payRight _ _ _ qq722 _ qq734)
   have qq737 := HeckeWeil.Money.payLeft _ _ _ qq669 _
     (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq729 qq685 _
     (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq93 _
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let qq738 := HeckeWeil.Money.scale 7098368000 qq54
   let qq739 := qq738 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq740 := qq722 + (qq739 + qq657 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq741 := HeckeWeil.Money.payLeft _ _ _ qq740 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq737)
   let qq742 := HeckeWeil.Money.scale 120772473215792405950879374270311282780825190400000 1 + qq93
   let qq743 := qq742 + qq685
   let qq744 := qq743 + qq669 + qq714
   let qq745 := qq744 + qq740
   have qq746 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780821634117632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq745 (qq730 + qq740) 1 qq741
   have qq747 := HeckeWeil.Money.payLeft _ _ _ qq669 _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 qq685 _ qq742 _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ _ _ _
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 _)))
   have qq748 := HeckeWeil.Money.payLeft _ _ _ qq740 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq747)
   have qq749 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780821634117632 1 qq745 (qq742 + (HeckeWeil.Money.scale 3549184000 qq43 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq669 + qq714 + qq740)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq748
   have qq751 := HeckeWeil.Money.payRight _ _ _ qq739 _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 qq656 _ qq654 _
     (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ _ qq655 _ (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 _)))
   have qq752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq751
   have qq753 := HeckeWeil.Money.payRight _ _ _ qq744 _ (HeckeWeil.Money.payRight _ _ _ qq722 _ qq752)
   have qq757 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 120772473215792405950879374270311282780814528651264
     (Real.log 1)
   have qq758 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq757
   have qq759 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq758)
   let qq760 := qq739 + (qq654 + (qq655 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   let qq761 := qq760 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have qq762 := HeckeWeil.Money.payLeft _ _ _ (qq722 + qq761) _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq759)
   have qq764 := HeckeWeil.Money.payLeaf 0 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
   have qq765 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq645 _ qq764)
   have qq766 := HeckeWeil.Money.payLeft _ _ _ qq761 _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq765)
   let qq767 := qq743 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902
     (Real.log 1) + qq668) + qq714
   have qq768 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
   have qq769 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq768
   have qq770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq769
   let qq771 := qq645 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
   let qq772 := qq721 + (qq771 + qq650)
   have qq773 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq770)
   let qq774 := qq772 + qq761
   let qq775 := qq772 + (qq760 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   let qq776 := qq767 + qq775
   have qq777 := HeckeWeil.Money.payScale 1774592000 1 (qq767 + qq774) qq776 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (HeckeWeil.Money.payRight _ _ _ qq767 _ qq773)
   have qq778 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   have qq779 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq778
   have qq780 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq779
   have qq781 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq780)
   have qq782 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq777 (HeckeWeil.Money.payRight _ _ _ qq767 _ qq781)
   have qq784 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 10647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq785 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902
     (Real.log 1)) _ qq784
   have qq786 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq785)
   have qq787 := HeckeWeil.Money.payLeft _ _ _ qq775 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq786)
   have qq788 := HeckeWeil.Money.payScale 1774592000 6 qq776
     (qq743 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902
     (Real.log 1) + qq668) + qq714 + qq775) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq787
   have qq789 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902 1774592000 (Real.log 1)
   have qq790 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq789
   have qq791 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq790)
   have qq792 := HeckeWeil.Money.payLeft _ _ _ qq775 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq791)
   have qq794 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have qq795 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ qq794
   have qq796 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq795
   have qq797 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq796)
   let qq798 := qq743 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100601383369902
     (Real.log 1) + qq668) + qq714
   have qq799 := HeckeWeil.Money.payScale 1774592000 1 (qq798 + qq774) (qq798 + (qq772 + (qq760 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 3549184000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) (HeckeWeil.Money.payRight _ _ _ qq798 _ qq797)
   have qq800 := HeckeWeil.Money.payLeaf 8880058368 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq801 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq800
   have qq802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq801
   have qq803 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq802
   have qq804 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq803)
   have qq805 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq799 (HeckeWeil.Money.payRight _ _ _ qq798 _ qq804)
   have qq807 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 10654650368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq795
   have qq808 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq807)
   have qq809 := HeckeWeil.Money.payLeaf 10654650368 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq810 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq809
   have qq811 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq810
   have qq812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq811
   have qq813 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq812)
   let qq814 := qq772 + (qq760 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 14203834368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq815 := HeckeWeil.Money.payScale 1774592000 2 (qq798 + (qq772 + (qq760 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 10654650368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq798 + qq814) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq798 _ qq813)
   have qq816 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100601383369902 1774592000 (Real.log 1)
   have qq817 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq816
   have qq818 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq817)
   have qq819 := HeckeWeil.Money.payLeft _ _ _ qq814 _ (HeckeWeil.Money.payLeft _ _ _ qq714 _ qq818)
   have qq823 := HeckeWeil.Money.payRight _ _ _ qq713 _ (@HeckeWeil.Money.payLeft 3556282368 _ qq635 qq703 _ (@HeckeWeil.Money.payRight 3556282368 _ _ qq634 _ (@HeckeWeil.Money.payLeaf 0 3556282368 _)))
   let qq824 := qq743 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902 (Real.log 1) + qq668)
   have qq825 := HeckeWeil.Money.payLeft _ _ _ qq814 _ (HeckeWeil.Money.payRight _ _ _ qq824 _ qq823)
   have qq826 := HeckeWeil.Money.payLeaf 14203834368 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq826
   have qq828 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq827
   have qq829 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq828
   have qq830 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq829)
   let qq831 := qq634 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq703
   let qq832 := qq713 + qq831
   let qq833 := qq824 + qq832
   let qq834 := qq760 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let qq835 := qq772 + qq834
   let qq836 := qq833 + qq835
   have qq837 := HeckeWeil.Money.payScale 3556282368 1 (qq833 + qq814) qq836 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq833 _ qq830)
   have qq838 := HeckeWeil.Money.payLeaf 3556282368 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have qq839 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq838
   have qq840 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq839
   have qq841 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq840
   have qq842 := HeckeWeil.Money.payRight _ _ _ qq772 _ (HeckeWeil.Money.payRight _ _ _ qq760 _ qq841)
   have qq843 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq837 (HeckeWeil.Money.payRight _ _ _ qq833 _ qq842)
   have qq845 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 7112564736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq846 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902
     (Real.log 1)) _ qq845
   have qq847 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq846)
   have qq848 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payLeft _ _ _ qq832 _ qq847)
   have qq849 := HeckeWeil.Money.payScale 3556282368 2 qq836
     (qq743 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902
     (Real.log 1) + qq668) + qq832 + qq835) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq848
   have qq850 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902 3556282368 (Real.log 1)
   have qq851 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq850
   have qq852 := HeckeWeil.Money.payRight _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq668 _ qq851)
   have qq853 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payLeft _ _ _ qq832 _ qq852)
   have qq855 := HeckeWeil.Money.payLeft _ _ _ qq831 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ qq672 qq420 (@HeckeWeil.Money.payRight 3549184000 _ qq627 qq712 qq420 (@HeckeWeil.Money.payLeaf 0 3549184000 qq420)))
   let qq856 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1) + qq668
   have qq857 := HeckeWeil.Money.payRight _ _ _ (qq743 + qq856) _ qq855
   have qq858 := HeckeWeil.Money.payLeft _ _ _ qq856 _ (@HeckeWeil.Money.payRight 3549184000 qq685 _ qq742 qq43 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ qq43 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 qq43)))
   let qq859 := qq712 + HeckeWeil.Money.scale 0 qq420
   let qq860 := qq859 + qq672 + qq831
   have qq861 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payLeft _ _ _ qq860 _ qq858)
   have qq862 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq36
   have qq863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 qq35) _ qq862
   have qq864 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368000 qq32) _ qq863
   have qq865 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1)) _ qq864
   let qq866 := HeckeWeil.Money.scale 7098368000 qq43 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq867 := qq742 + qq866
   have qq868 := HeckeWeil.Money.payLeft _ _ _ qq860 _ (HeckeWeil.Money.payRight _ _ _ qq867 _ qq865)
   have qq869 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq861 (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq868)
   have qq871 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ qq860 qq32 (@HeckeWeil.Money.payRight 3549184000 _ qq856 qq867 qq32 (@HeckeWeil.Money.payRight 3549184000 qq621 qq668 _ qq32
     (HeckeWeil.Money.payLeft _ _ _ qq620 _ qq663))))
   have qq872 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq871 (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq868)
   have qq873 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq35
   have qq874 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 qq36) _ qq873
   have qq875 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 qq32) _ qq874
   have qq876 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1)) _ qq875
   have qq877 := HeckeWeil.Money.payLeft _ _ _ qq860 _ (HeckeWeil.Money.payRight _ _ _ qq867 _ qq876)
   have qq879 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq421) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq418)
   have qq880 := HeckeWeil.Money.payRight _ _ _ qq859 _ (HeckeWeil.Money.payRight _ _ _ qq629 _ qq879)
   let qq881 := HeckeWeil.Money.scale 3549184000 qq32 + (HeckeWeil.Money.scale 7098368000 qq35 + HeckeWeil.Money.scale 3549184000 qq36)
   let qq882 := qq867 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1) + qq881)
   have qq883 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payLeft _ _ _ qq831 _ qq880)
   have qq884 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq418) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq421)
   have qq885 := HeckeWeil.Money.payRight _ _ _ qq859 _ (HeckeWeil.Money.payRight _ _ _ qq629 _ qq884)
   have qq886 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payLeft _ _ _ qq831 _ qq885)
   have qq887 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq419
   have qq888 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq418 + qq631) _ qq887
   have qq889 := HeckeWeil.Money.payLeft _ _ _ qq831 _ (HeckeWeil.Money.payRight _ _ _ qq859 _ qq888)
   have qq890 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payRight _ _ _ qq882 _ qq889)
   have qq891 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq886) qq890
   have qq896 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 3549184000 qq46
   have qq897 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq420) _ qq896
   have qq898 := HeckeWeil.Money.payLeft _ _ _ (qq629 + (HeckeWeil.Money.scale 0 qq418 + qq631)) _ qq897
   have qq899 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payLeft _ _ _ qq831 _ qq898)
   have qq900 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780828739584000 qq46) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq420)
   have qq901 := HeckeWeil.Money.payLeft _ _ _ (qq629 + (HeckeWeil.Money.scale 0 qq418 + qq631)) _ qq900
   have qq902 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payLeft _ _ _ qq831 _ qq901)
   have qq903 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq899) (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq902)
   let qq905 := HeckeWeil.Money.scale 120772473215792405950879374270311282780828739584000 qq46 + qq627
   let qq906 := qq905 + (qq629 + (HeckeWeil.Money.scale 0 qq418 + qq631))
   have qq907 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq417)
   have qq908 := HeckeWeil.Money.payRight _ _ _ qq906 _ (HeckeWeil.Money.payLeft _ _ _ qq703 _ qq907)
   have qq909 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payRight _ _ _ qq882 _ qq908)
   have qq910 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq911 := HeckeWeil.Money.scale 0 qq417
   have qq912 := HeckeWeil.Money.payLeft _ _ _ qq703 _ (HeckeWeil.Money.payRight _ _ _ qq911 _ qq910)
   have qq913 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payRight _ _ _ qq906 _ qq912)
   let qq914 := qq911 + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq703
   have qq915 := HeckeWeil.Money.payLeft _ _ _ qq914 _ (@HeckeWeil.Money.payRight 3549184000 _ qq632 qq905 qq418 (@HeckeWeil.Money.payRight 3549184000 _ _ qq629 qq418 (@HeckeWeil.Money.payLeft 3549184000 _ qq630 qq631 qq418
     (HeckeWeil.Money.payLeaf 0 3549184000 qq418))))
   have qq916 := HeckeWeil.Money.payLeft _ _ _ qq835 _ (HeckeWeil.Money.payRight _ _ _ qq882 _ qq915)
   have qq917 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq913) qq916
   have qq919 := HeckeWeil.Money.payRight _ _ _ qq721 _ (@HeckeWeil.Money.payRight 7098368 _ qq650 qq771 qq416 (@HeckeWeil.Money.payLeft 7098368 _ qq646 qq649 qq416 (@HeckeWeil.Money.payLeaf 0 7098368 qq416)))
   let qq920 := qq905 + qq632
   have qq921 := HeckeWeil.Money.payRight _ _ _ (qq882 + (qq920 + qq914)) _ (HeckeWeil.Money.payLeft _ _ _ qq834 _ qq919)
   have qq922 := HeckeWeil.Money.payLeaf 3549184000 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have qq923 := HeckeWeil.Money.payLeft _ _ _ qq703 _ (HeckeWeil.Money.payRight _ _ _ qq911 _ qq922)
   have qq924 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payRight _ _ _ qq920 _ qq923)
   let qq925 := HeckeWeil.Money.scale 0 qq416
   let qq926 := qq721 + (qq771 + (qq925 + qq649)) + qq834
   let qq927 := qq911 + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq928 := qq927 + qq703
   have qq929 := HeckeWeil.Money.payLeft _ _ _ qq928 _ (@HeckeWeil.Money.payLeft 7098368 qq905 _ qq632 qq46 (@HeckeWeil.Money.payLeft 7098368 _ _ qq627 qq46
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780828739584000 7098368 qq46)))
   have qq930 := HeckeWeil.Money.payLeft _ _ _ qq926 _ (HeckeWeil.Money.payRight _ _ _ qq882 _ qq929)
   have qq931 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq926 _ qq924) qq930
   have qq933 := HeckeWeil.Money.payRight _ _ _ qq771 _ (@HeckeWeil.Money.payRight 7098368000 _ qq649 qq925 qq410 (@HeckeWeil.Money.payLeft 7098368000 _ qq647 qq648 qq410 (@HeckeWeil.Money.payLeaf 0 7098368000 qq410)))
   have qq934 := HeckeWeil.Money.payLeft _ _ _ qq834 _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq933)
   let qq935 := qq882 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780828746682368 qq46 + qq627 + qq632 + qq928)
   let qq936 := HeckeWeil.Money.scale 0 qq410 + qq648
   let qq937 := qq935 + (qq721 + (qq771 + (qq925 + qq936)) + qq834)
   have qq938 := HeckeWeil.Money.payScale 7098368 1000 qq937 (qq935 + qq926) qq410 (HeckeWeil.Money.payRight _ _ _ qq935 _ qq934)
   have qq939 := HeckeWeil.Money.payRight _ _ _ qq721 _ (@HeckeWeil.Money.payRight 7098368 _ _ qq771 qq416 (@HeckeWeil.Money.payLeft 7098368 qq925 qq646 qq936 qq416 (@HeckeWeil.Money.payLeaf 0 7098368 qq416)))
   have qq940 := HeckeWeil.Money.payRight _ _ _ qq935 _ (HeckeWeil.Money.payLeft _ _ _ qq834 _ qq939)
   let qq941 := qq771 + (qq646 + qq936)
   have qq942 := HeckeWeil.Money.payScale 7098368 1 qq937 (qq935 + (qq721 + qq941 + qq834)) qq416 qq940
   have qq944 := HeckeWeil.Money.payRight _ _ _ qq935 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq834 qq412 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq941 qq412 (@HeckeWeil.Money.payLeft 7098368000 qq707 _ qq720 qq412 qq701)))
   have qq945 := HeckeWeil.Money.payLeft _ _ _ qq941 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq720 qq413 (@HeckeWeil.Money.payRight 7098368000 _ _ qq640 qq413 (@HeckeWeil.Money.payLeaf 7098368000 7098368000 qq413)))
   have qq946 := HeckeWeil.Money.payRight _ _ _ qq935 _ (HeckeWeil.Money.payLeft _ _ _ qq834 _ qq945)
   have qq950 := HeckeWeil.Money.payRight _ _ _ qq771 _ (@HeckeWeil.Money.payRight 7098368000 _ qq936 qq646 qq409 (@HeckeWeil.Money.payRight 7098368000 _ qq648 _ qq409 (@HeckeWeil.Money.payLeaf 0 7098368000 qq409)))
   let qq951 := qq640 + HeckeWeil.Money.scale 14196736000 qq413
   let qq952 := qq951 + qq720
   have qq953 := HeckeWeil.Money.payLeft _ _ _ qq834 _ (HeckeWeil.Money.payRight _ _ _ qq952 _ qq950)
   have qq954 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq409) _ (HeckeWeil.Money.payLeaf 0 7098368000 qq410)
   have qq955 := HeckeWeil.Money.payRight _ _ _ qq771 _ (HeckeWeil.Money.payRight _ _ _ qq646 _ qq954)
   have qq956 := HeckeWeil.Money.payLeft _ _ _ qq834 _ (HeckeWeil.Money.payRight _ _ _ qq952 _ qq955)
   have qq957 := HeckeWeil.Money.payLeft _ _ _ qq928 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq632 qq46 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq627 qq46
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780828746682368 7098368000 qq46)))
   let qq958 := qq646 + (qq647 + HeckeWeil.Money.scale 0 qq409)
   have qq959 := HeckeWeil.Money.payLeft _ _ _ (qq952 + (qq771 + qq958) + qq834) _ (HeckeWeil.Money.payRight _ _ _ qq882 _ qq957)
   have qq960 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq935 _ qq956) qq959
   have qq962 := HeckeWeil.Money.payRight _ _ _ qq952 _ (@HeckeWeil.Money.payLeft 1774592000 _ qq771 qq958 qq405 (@HeckeWeil.Money.payLeft 1774592000 _ qq645 _ qq405 (@HeckeWeil.Money.payLeaf 0 1774592000 qq405)))
   let qq963 := HeckeWeil.Money.scale 120772473215792405950879374270311282780835845050368 qq46 + qq627 + qq632
   let qq964 := qq882 + (qq963 + qq928)
   have qq965 := HeckeWeil.Money.payRight _ _ _ qq964 _ (HeckeWeil.Money.payLeft _ _ _ qq834 _ qq962)
   have qq966 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq405) _ qq764
   have qq967 := HeckeWeil.Money.payRight _ _ _ qq952 _ (HeckeWeil.Money.payLeft _ _ _ qq958 _ qq966)
   have qq968 := HeckeWeil.Money.payRight _ _ _ qq964 _ (HeckeWeil.Money.payLeft _ _ _ qq834 _ qq967)
   have qq969 := HeckeWeil.Money.payRight _ _ _ qq951 _ (@HeckeWeil.Money.payRight 1774592000 qq717 _ qq641 qq401 (@HeckeWeil.Money.payRight 1774592000 qq642 _ _ qq401 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq401)))
   let qq970 := HeckeWeil.Money.scale 0 qq405 + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
   let qq971 := qq970 + qq958
   have qq972 := HeckeWeil.Money.payLeft _ _ _ qq834 _ (HeckeWeil.Money.payLeft _ _ _ qq971 _ qq969)
   have qq973 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq968 (HeckeWeil.Money.payRight _ _ _ qq964 _ qq972)
   have qq975 := HeckeWeil.Money.payRight _ _ _ qq927 _ (@HeckeWeil.Money.payRight 1774592000 _ qq636 qq681 qq402 (@HeckeWeil.Money.payRight 1774592000 _ _ _ qq402 (HeckeWeil.Money.payLeaf 0 1774592000 qq402)))
   have qq976 := HeckeWeil.Money.payRight _ _ _ qq882 _ (HeckeWeil.Money.payRight _ _ _ qq963 _ qq975)
   have qq977 := HeckeWeil.Money.payLeft _ _ _ (qq952 + qq971 + qq834) _ qq976
   have qq978 := HeckeWeil.Money.payRight _ _ _ qq951 _ (@HeckeWeil.Money.payRight 1774592000 qq717 _ qq641 qq403 (@HeckeWeil.Money.payLeft 1774592000 _ _ qq642 qq403 (@HeckeWeil.Money.payLeaf 0 1774592000 qq403)))
   have qq979 := HeckeWeil.Money.payLeft _ _ _ qq834 _ (HeckeWeil.Money.payLeft _ _ _ qq971 _ qq978)
   let qq980 := qq963 + (qq927 + qq682)
   let qq981 := qq882 + qq980
   have qq982 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq977 (HeckeWeil.Money.payRight _ _ _ qq981 _ qq979)
   have qq984 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 120772473215792405950879374270311282780821634117632
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq985 := HeckeWeil.Money.payLeft _ _ _ (qq654 + (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq738 _ qq984)
   have qq986 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq985
   let qq987 := qq951 + qq643 + qq971
   have qq988 := HeckeWeil.Money.payRight _ _ _ qq981 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq986)
   have qq989 := HeckeWeil.Money.payLeaf 0 120772473215792405950879374270311282780821634117632 qq61
   have qq990 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq989
   have qq991 := HeckeWeil.Money.payRight _ _ _ qq739 _ (HeckeWeil.Money.payRight _ _ _ qq654 _ qq990)
   have qq992 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq991
   have qq993 := HeckeWeil.Money.payRight _ _ _ qq981 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq992)
   let qq994 := qq738 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq995 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 qq59
   have qq996 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq995
   have qq997 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq994 _ qq996)
   have qq998 := HeckeWeil.Money.payRight _ _ _ qq981 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq997)
   have qq1000 := HeckeWeil.Money.payLeaf 17760116736 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1001 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270
     (Real.log 1)) _ qq1000
   have qq1002 := HeckeWeil.Money.payRight _ _ _ qq867 _ (HeckeWeil.Money.payLeft _ _ _ qq881 _ qq1001)
   let qq1003 := HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 qq59
   let qq1004 := qq987 + (qq994 + (qq1003 + (HeckeWeil.Money.scale 0 qq61 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1005 := HeckeWeil.Money.payLeft _ _ _ qq1004 _ (HeckeWeil.Money.payLeft _ _ _ qq980 _ qq1002)
   let qq1006 := HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1) + qq881
   let qq1007 := qq867 + qq1006 + qq980 + qq1004
   have qq1008 := HeckeWeil.Money.payScale 174224571863520493293247799005065324265466869760000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 10000 qq1007 (qq981 + qq1004) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq1005
   have qq1009 := HeckeWeil.Money.payLeft _ _ _ qq1006 _
     (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 qq742 _ qq866 _
     (@HeckeWeil.Money.payLeft 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 _ _ qq93 _
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 _)))
   have qq1010 := HeckeWeil.Money.payLeft _ _ _ qq1004 _ (HeckeWeil.Money.payLeft _ _ _ qq980 _ qq1009)
   let qq1011 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + qq93
   let qq1012 := qq1011 + qq866 + qq1006 + qq980
   have qq1013 := HeckeWeil.Money.payScale 174224571863520493293247799005065324265466869760000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 6932 qq1007 (qq1012 + qq1004) 1 qq1010
   have qq1017 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq1018 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq61) _ qq1017
   have qq1019 := HeckeWeil.Money.payRight _ _ _ qq994 _ (HeckeWeil.Money.payRight _ _ _ qq1003 _ qq1018)
   have qq1020 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1019
   have qq1021 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq1020)
   have qq1022 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ _ qq994 qq61
     (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ qq656 qq1003 qq61 (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ qq655 _ qq61 qq989)))
   have qq1023 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq1022)
   let qq1025 := qq1003 + qq656
   have qq1026 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq732
   have qq1027 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq1025 _ qq1026)
   have qq1028 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq987 _ qq1027)
   have qq1029 := HeckeWeil.Money.payLeft _ _ _ qq1006 _ (@HeckeWeil.Money.payRight 3549184000 qq866 _ qq1011 qq43 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ qq43 (@HeckeWeil.Money.payLeaf 7098368000 3549184000 qq43)))
   let qq1030 := qq653 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1025 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have qq1031 := HeckeWeil.Money.payLeft _ _ _ (qq987 + qq1030) _ (HeckeWeil.Money.payLeft _ _ _ qq980 _ qq1029)
   have qq1033 := HeckeWeil.Money.payLeft _ _ _ qq971 _ (@HeckeWeil.Money.payLeft 7098368000 _ qq951 qq643 qq413 (@HeckeWeil.Money.payRight 7098368000 _ _ qq640 qq413 (@HeckeWeil.Money.payLeaf 7098368000 7098368000 qq413)))
   let qq1034 := HeckeWeil.Money.scale 10647552000 qq43 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq1035 := qq1011 + qq1034
   let qq1036 := qq1035 + qq1006
   let qq1037 := qq1036 + qq980
   have qq1038 := HeckeWeil.Money.payRight _ _ _ qq1037 _ (HeckeWeil.Money.payLeft _ _ _ qq1030 _ qq1033)
   have qq1039 := HeckeWeil.Money.payRight _ _ _ qq970 _ (@HeckeWeil.Money.payRight 7098368000 _ qq649 qq646 qq409 (@HeckeWeil.Money.payRight 7098368000 _ qq648 qq647 qq409 (@HeckeWeil.Money.payLeaf 0 7098368000 qq409)))
   have qq1040 := HeckeWeil.Money.payLeft _ _ _ qq1030 _ (HeckeWeil.Money.payRight _ _ _ qq644 _ qq1039)
   have qq1042 := HeckeWeil.Money.payRight _ _ _ qq927 _ (@HeckeWeil.Money.payLeft 1774592000 _ qq681 qq636 qq415 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq415))
   have qq1043 := HeckeWeil.Money.payRight _ _ _ qq1036 _ (HeckeWeil.Money.payRight _ _ _ qq963 _ qq1042)
   have qq1044 := HeckeWeil.Money.payLeft _ _ _ (qq644 + (qq970 + qq650) + qq1030) _ qq1043
   have qq1045 := HeckeWeil.Money.payRight _ _ _ qq644 _ (@HeckeWeil.Money.payLeft 1774592000 qq970 _ qq650 qq405 (@HeckeWeil.Money.payLeft 1774592000 _ qq645 _ qq405 (@HeckeWeil.Money.payLeaf 0 1774592000 qq405)))
   let qq1046 := qq927 + qq637
   let qq1047 := qq963 + qq1046
   let qq1048 := qq1036 + qq1047
   have qq1049 := HeckeWeil.Money.payRight _ _ _ qq1048 _ (HeckeWeil.Money.payLeft _ _ _ qq1030 _ qq1045)
   have qq1051 := HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1052 := HeckeWeil.Money.payLeft _ _ _ qq1025 _ (HeckeWeil.Money.payRight _ _ _ qq653 _ qq1051)
   have qq1053 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1052
   have qq1054 := HeckeWeil.Money.payRight _ _ _ qq1048 _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq1053)
   have qq1055 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006
     (Real.log 1)
   have qq1056 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1055
   have qq1057 := HeckeWeil.Money.payRight _ _ _ qq1035 _ (HeckeWeil.Money.payLeft _ _ _ qq881 _ qq1056)
   let qq1058 := qq653 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1059 := HeckeWeil.Money.payLeft _ _ _ (qq652 + (qq1058 + qq1025 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) _ (HeckeWeil.Money.payLeft _ _ _ qq1047 _ qq1057)
   have qq1063 := HeckeWeil.Money.payRight _ _ _ qq1058 _ (HeckeWeil.Money.payLeft _ _ _ qq656 _ qq995)
   have qq1064 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1063
   let qq1065 := qq1035 + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3484491437270409865864955980101306485309337395199999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639570160253276 (Real.log 1) + qq881)
   have qq1066 := HeckeWeil.Money.payRight _ _ _ (qq1065 + qq1047) _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq1064)
   have qq1067 := HeckeWeil.Money.payLeft _ _ _ qq1046 _ (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ _ qq632 qq46
     (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ _ qq627 qq46 (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780835845050368 120772473215792405950879374270311282780821634117632 qq46)))
   let qq1068 := qq652 + (qq1058 + qq657 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1069 := HeckeWeil.Money.payLeft _ _ _ qq1068 _ (HeckeWeil.Money.payRight _ _ _ qq1065 _ qq1067)
   have qq1071 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)
   have qq1072 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1071
   have qq1073 := HeckeWeil.Money.payRight _ _ _ qq1035 _ (HeckeWeil.Money.payLeft _ _ _ qq881 _ qq1072)
   let qq1074 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168000 qq46 + qq627 + qq632 + qq1046
   have qq1075 := HeckeWeil.Money.payLeft _ _ _ qq1068 _ (HeckeWeil.Money.payLeft _ _ _ qq1074 _ qq1073)
   have qq1076 := HeckeWeil.Money.payLeaf 17760116736 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1077 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq1076
   have qq1078 := HeckeWeil.Money.payRight _ _ _ qq1035 _ (HeckeWeil.Money.payLeft _ _ _ qq881 _ qq1077)
   have qq1079 := HeckeWeil.Money.payLeft _ _ _ qq1068 _ (HeckeWeil.Money.payLeft _ _ _ qq1074 _ qq1078)
   let qq1080 := qq1035 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319802840243374 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1) + qq881) + qq1074
   have qq1081 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 1
     (qq1035 + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1) + qq881) + qq1074 + qq1068) (qq1080 + qq1068) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1079
   have qq1082 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 qq1058 _ qq657 _
     (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 _ _ qq653 _
     (@HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 _)))
   have qq1083 := HeckeWeil.Money.payRight _ _ _ qq1080 _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq1082)
   have qq1084 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1081 qq1083
   have qq1086 := HeckeWeil.Money.payLeft _ _ _ qq1046 _ (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780825190400000 qq628 _ qq632 qq46
     (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780825190400000 _ _ qq627 qq46 (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780832288768000 120772473215792405950879374270311282780825190400000 qq46)))
   let qq1087 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq881
   let qq1088 := qq729 + qq1034 + qq1087
   let qq1089 := qq652 + (qq658 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1090 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payRight _ _ _ qq1088 _ qq1086)
   have qq1091 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 120772473215792405950879374270311282780825190400000 1
   have qq1092 := HeckeWeil.Money.payLeft _ _ _ qq1034 _ (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq1091)
   have qq1093 := HeckeWeil.Money.payLeft _ _ _ qq1074 _ (HeckeWeil.Money.payLeft _ _ _ qq1087 _ qq1092)
   have qq1094 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1090 (HeckeWeil.Money.payLeft _ _ _ qq1089 _ qq1093)
   have qq1095 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319802840243374 15458876571621427961712559906599844195945624371200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1096 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq1095
   have qq1097 := HeckeWeil.Money.payRight _ _ _ qq1035 _ (HeckeWeil.Money.payLeft _ _ _ qq881 _ qq1096)
   have qq1098 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payLeft _ _ _ qq1074 _ qq1097)
   let qq1099 := qq1080 + qq1089
   have qq1100 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780825190400000 128 qq1099 (qq1035 + qq1087 + qq1074 + qq1089) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1098
   have qq1101 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1094 (HeckeWeil.Money.payNeg _ _ _ _ qq1100)
   let qq1102 := qq633 + qq1046
   have qq1103 := HeckeWeil.Money.payScale 354918400000 340282366920938463463374607431768211456 (qq1088 + qq1102 + qq1089) qq1099 qq303 qq1101
   have qq1104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1) _
     (HeckeWeil.Money.payLeaf 0 354918400000 qq41)
   have qq1105 := HeckeWeil.Money.payLeft _ _ _ qq1087 _ (HeckeWeil.Money.payLeft _ _ _ qq1034 _ qq1104)
   have qq1106 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payLeft _ _ _ qq1102 _ qq1105)
   let qq1108 := qq623 + qq1034
   have qq1109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1)) _ qq875
   have qq1110 := HeckeWeil.Money.payLeft _ _ _ qq1102 _ (HeckeWeil.Money.payRight _ _ _ qq1108 _ qq1109)
   have qq1111 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374 3549184000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq1111
   have qq1113 := HeckeWeil.Money.payRight _ _ _ qq1108 _ (HeckeWeil.Money.payLeft _ _ _ qq621 _ qq1112)
   have qq1114 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payLeft _ _ _ qq1102 _ qq1113)
   let qq1115 := qq1108 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265430760627374 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq621)
   have qq1116 := HeckeWeil.Money.payScale 3549184000 1 (qq1108 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1) + qq621) + qq1102 + qq1089) (qq1115 + qq1102 + qq1089) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1114
   have qq1117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq417)
   have qq1118 := HeckeWeil.Money.payRight _ _ _ qq633 _ (HeckeWeil.Money.payLeft _ _ _ qq637 _ qq1117)
   have qq1119 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payRight _ _ _ qq1115 _ qq1118)
   have qq1120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1116 qq1119
   have qq1122 := HeckeWeil.Money.payLeaf 8880058368 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq1123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1122
   have qq1124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq1123
   have qq1125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq1124
   have qq1126 := HeckeWeil.Money.payRight _ _ _ qq652 _ (HeckeWeil.Money.payRight _ _ _ qq658 _ qq1125)
   let qq1127 := qq1115 + qq639
   let qq1128 := qq1127 + qq660
   have qq1129 := HeckeWeil.Money.payScale 2167983 4096 qq1128 (qq1127 + qq1089) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1127 _ qq1126)
   have qq1130 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265430760627374 41239372626 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq1130
   have qq1132 := HeckeWeil.Money.payRight _ _ _ qq1108 _ (HeckeWeil.Money.payLeft _ _ _ qq621 _ qq1131)
   have qq1133 := HeckeWeil.Money.payLeft _ _ _ qq660 _ (HeckeWeil.Money.payLeft _ _ _ qq639 _ qq1132)
   have qq1134 := HeckeWeil.Money.payScale 2167983 19022 qq1128 (qq1108 + qq622 + qq639 + qq660) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1133
   have qq1141 := fun (qq581 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq303 ≤ qq41) (qq582 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (qq583 : qq59 ≤ qq46) (qq584 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (qq585 : qq59 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq61)
     (qq586 : qq401 = qq402 + qq403) (qq587 : qq405 = Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) + qq401) (qq588 : qq409 = qq410 + qq46) (qq589 : qq411 = qq412 + qq413) (qq590 : qq415 ≤ qq405)
     (qq591 : HeckeWeil.Money.scale 1000 qq410 = HeckeWeil.Money.scale 1 qq416) (qq592 : qq413 ≤ qq409) (qq593 : qq416 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq46) (qq594 : qq417 = Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) + qq418) (qq595 : qq419 = qq46 + qq420) (qq596 : qq418 = qq421 + qq419) (qq597 : qq35 = qq422) (qq598 : qq420 = qq43 + qq36) (qq599 : qq54 ≤ qq43) (qq600 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq61) (qq601 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq602 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq603 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (qq604 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq605 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq606 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (qq607 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) (qq608 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq609 : Real.log 1 = 0) (qq610 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq611 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq612 : qq54 = HeckeWeil.Money.scale 100 qq41) (qq613 : qq403 = qq423) (qq614 : qq412 = -qq46) (qq615 : qq402 = -qq424) (qq616 : qq424 = HeckeWeil.Money.scale 6 qq43) (qq617 : qq415 = qq425) (qq618 : qq32 = -qq43) =>
     have qq666 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq661) (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq665) (HeckeWeil.Money.flipEq _ _ qq618) :); have qq677 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq674 qq676
     (HeckeWeil.Money.flipEq _ _ qq617) :); have qq690 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq687 (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq689) (HeckeWeil.Money.flipEq _ _ qq616) :); have qq699 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq693) qq698 (HeckeWeil.Money.weakenEq _ _ qq615) :); have qq700 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq666 qq677) (HeckeWeil.Money.stepLL _ _ _ qq690 qq699) :);
     have qq709 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq705 (HeckeWeil.Money.payNeg _ _ _ _ qq708) (HeckeWeil.Money.weakenEq _ _ qq614) :); have qq726 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq715 _ qq711) qq725 (HeckeWeil.Money.weakenEq _ _ qq613) :); have qq736 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq731 qq735 (HeckeWeil.Money.flipEq _ _ qq612) :);
     have qq750 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq746 qq749 (@HeckeWeil.Money.flipEq _ _ qq611) :); have qq754 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq748 qq753 (@HeckeWeil.Money.flipEq _ _ qq610) :);
     have qq755 := (HeckeWeil.Money.stepLL _ _ _ qq736 (HeckeWeil.Money.stepLL _ _ _ qq750 qq754) :); have qq756 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq709 qq726) qq755 :);
     have qq763 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 120772473215792405950879374270311282780814528651264 _) qq762 (HeckeWeil.Money.flipEq _ _ qq609) :); have qq783 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq767 _ qq766) qq782 (@HeckeWeil.Money.weakenEq _ _ qq607) :); have qq793 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq767 _ qq781)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq788 qq792) (@HeckeWeil.Money.weakenEq _ _ qq606) :); have qq806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1774592000 qq774 qq775 _ _ qq773) qq805
     (@HeckeWeil.Money.weakenEq _ _ qq605) :); have qq820 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq798 _ qq808) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq815 qq819) (@HeckeWeil.Money.weakenEq _ _ qq604) :);
     have qq821 := (HeckeWeil.Money.stepLL _ _ _ qq793 (HeckeWeil.Money.stepLL _ _ _ qq806 qq820) :); have qq822 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq763 qq783) qq821 :);
     have qq844 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq825 qq843 (@HeckeWeil.Money.weakenEq _ _ qq603) :); have qq854 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq833 _ qq842)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq849 qq853) (@HeckeWeil.Money.weakenEq _ _ qq602) :); have qq870 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq857) qq869
     (@HeckeWeil.Money.weakenEq qq420 _ qq598) :); have qq878 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq872 (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq877) (HeckeWeil.Money.flipEq _ _ qq597) :); have qq892 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq835 _ qq883) qq891 (@HeckeWeil.Money.weakenEq qq418 _ qq596) :); have qq893 := (HeckeWeil.Money.stepLL _ _ _ qq870 (HeckeWeil.Money.stepLL _ _ _ qq878 qq892) :);
     have qq894 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq844 qq854) qq893 :); have qq895 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq700 qq756) (HeckeWeil.Money.stepLL _ _ _ qq822 qq894) :);
     have qq904 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq890 qq903 (@HeckeWeil.Money.weakenEq qq419 _ qq595) :); have qq918 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq909 qq917 (@HeckeWeil.Money.weakenEq qq417 _ qq594) :);
     have qq932 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq921 qq931 (@HeckeWeil.Money.weakenEq qq416 _ qq593) :); have qq943 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq938 qq942 (@HeckeWeil.Money.weakenEq _ _ qq591) :);
     have qq947 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 7098368000 _ _ qq935 qq411 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq834 qq411 (@HeckeWeil.Money.payLeft 7098368000 _ qq721 qq941 qq411 qq718)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq944 qq946) (@HeckeWeil.Money.weakenEq qq411 _ qq589) :); have qq948 := (HeckeWeil.Money.stepLL _ _ _ qq932 (HeckeWeil.Money.stepLL _ _ _ qq943 qq947) :);
     have qq949 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq904 qq918) qq948 :); have qq961 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq935 _ qq953) qq960
     (@HeckeWeil.Money.weakenEq qq409 _ qq588) :); have qq974 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq965 qq973 (@HeckeWeil.Money.weakenEq qq405 _ qq587) :); have qq983 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq964 _ qq972) qq982 (@HeckeWeil.Money.weakenEq qq401 _ qq586) :); have qq999 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq988 qq993) qq998
     (@HeckeWeil.Money.flipEq qq59 _ qq585) :); have qq1014 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1008 qq1013 qq608 :); have qq1015 := (HeckeWeil.Money.stepLT _ _ _ qq983 (HeckeWeil.Money.stepLT _ _ _ qq999 qq1014) :);
     have qq1016 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq961 qq974) qq1015 :); have qq1024 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1021 qq1023 qq600 :);
     have qq1032 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1028 qq1031 qq599 :); have qq1041 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1038 (HeckeWeil.Money.payRight _ _ _ qq1037 _ qq1040) qq592 :);
     have qq1050 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1044 qq1049 qq590 :); have qq1060 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1054 qq1059 qq584 :); have qq1061 := (HeckeWeil.Money.stepLT _ _ _ qq1041
     (HeckeWeil.Money.stepLT _ _ _ qq1050 qq1060) :); have qq1062 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1024 qq1032) qq1061 :); have qq1070 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1066 qq1069 qq583 :);
     have qq1085 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1075 qq1084 qq582 :); have qq1107 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1103 qq1106 qq581 :); have qq1135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1129 qq1134 qq601 :);
     have qq1140 := (fun (qq619 : qq35 ≤ qq426) => have qq1121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1089 _ qq1110) qq1120 qq619 :); have qq1136 := (HeckeWeil.Money.stepLL _ _ _ qq1107
     (HeckeWeil.Money.stepLL _ _ _ qq1121 qq1135) :); have qq1137 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1070 qq1085) qq1136 :); have qq1138 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq949 qq1016) (HeckeWeil.Money.stepTT _ _ _ qq1062 qq1137) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq895 qq1138) :) :); (HeckeWeil.Money.refuteLe _ _ qq1140 :)
   have qq1147 := HeckeWeil.Money.payLeft _ _ _ qq339 _ (HeckeWeil.Money.payLeaf 2 2 qq6)
   have qq1148 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq323 + qq331) _ qq1147
   have qq1149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq6) _ (HeckeWeil.Money.payLeaf 2 2 qq321)
   have qq1150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq323 + qq331) _ qq1149
   have qq1151 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1148 qq1150
   let qq1153 := HeckeWeil.Money.scale 4 qq321
   have qq1154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq6 + qq1153) _ qq353
   have qq1155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq34 + qq329) _ (HeckeWeil.Money.payLeaf 0 2 qq323)
   have qq1156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq6 + qq1153) _ qq1155
   let qq1159 := qq333 + qq339
   have qq1160 := HeckeWeil.Money.payScale 1 2 (qq1159 + qq368) (qq1159 + qq365) qq51 (@HeckeWeil.Money.payRight 2 qq368 qq365 _ qq51 (@HeckeWeil.Money.payRight 2 _ _ qq330 qq51 (@HeckeWeil.Money.payRight 2 qq329 qq361 _ qq51
     (HeckeWeil.Money.payLeaf 2 2 qq51))))
   have qq1161 := HeckeWeil.Money.payRight _ _ _ qq1159 _ (@HeckeWeil.Money.payRight 1 _ qq331 qq330 qq34 (@HeckeWeil.Money.payLeft 1 _ _ qq329 qq34 (@HeckeWeil.Money.payLeaf 1 1 qq34)))
   have qq1166 := fun (qq1142 : qq323 = qq323) (qq1143 : qq34 < qq323) (qq1144 : qq6 ≤ qq51) (qq1145 : qq339 < qq34) => have qq1152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq332 _ qq323
     (@HeckeWeil.Money.payLeft 2 _ qq330 qq331 qq323 (@HeckeWeil.Money.payLeaf 0 2 qq323))) qq1151 (HeckeWeil.Money.weakenEq _ _ qq1142) :); have qq1157 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1154 qq1156 qq1143 :);
     have qq1158 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq321 (@HeckeWeil.Money.payLeft 2 _ _ _ qq321 (@HeckeWeil.Money.payRight 2 qq339 qq1153 qq333 qq321 (HeckeWeil.Money.payLeaf 2 2 qq321))))
     (@HeckeWeil.Money.payRight 1 _ qq365 _ qq34 (HeckeWeil.Money.payRight _ _ _ qq330 _ qq362)) qq1145 :); have qq1165 := (fun (qq1146 : qq329 < qq34) => have qq1162 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1160 qq1161 qq1146 :);
     have qq1163 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ qq6 qq51 (@HeckeWeil.Money.payLeft 2 _ _ _ qq6 (@HeckeWeil.Money.payLeft 2 qq333 _ qq1153 qq6 (HeckeWeil.Money.payLeaf 2 2 qq6)))
     (@HeckeWeil.Money.payRight 2 _ _ _ qq51 (HeckeWeil.Money.payRight _ _ _ qq330 _ qq358)) qq1144) (HeckeWeil.Money.stepTT _ _ _ qq1158 qq1162) :); have qq1164 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq1152 qq1157) qq1163 :); (HeckeWeil.Money.crash _ qq1164 :) :); (HeckeWeil.Money.refuteLt _ _ qq1165 :)
   have qq1167 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq141 (scale_pos q))
   have qq1168 := HeckeWeil.Money.DB.logPosLe _ _ qq137 (HeckeWeil.Money.weakenEq _ _ qq136)
   have qq1169 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq40 50) qq140
   have qq1170 := HeckeWeil.Money.DB.mulNN _ _ qq1169 (HeckeWeil.Money.relax _ _ (scale_pos q))
   have qq1171 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have qq1172 := HeckeWeil.Money.LogConst.splitLog 15624 624 1 24 rfl
   have qq1173 := HeckeWeil.Money.LogConst.splitLog 999999 15624 1 63 rfl
   have qq1174 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq57)
   have qq1175 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 3 : ℝ) :)
   have qq1176 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 2)
   have qq1177 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 2
   have qq1178 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1177 (HeckeWeil.Money.NormLemma.qp_pow 9 0 3 999 0 rfl)
   have qq1179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1176 qq1178)
   have qq1180 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1179) (HeckeWeil.Money.NormLemma.qp_inv 999 0)
   have qq1181 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1180
   have qq1182 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 999)
   have qq1183 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1175 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1181 qq1182)
   have qq1184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 3) qq1183
   have qq1185 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq406 (@HeckeWeil.Money.NormLemma.co₂ _ qq41 qq41 _ _ (@HeckeWeil.Money.NormLemma.rr qq41) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm qq41 _)) qq1184
   have qq1186 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1185 (HeckeWeil.Money.NormLemma.rr qq41)
   have qq1187 := HeckeWeil.Money.Translate.r_le _ (@HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.001) (ParamV.h u)) _ _ (HeckeWeil.Money.NormLemma.rr qq397) qq1186
   have qq1188 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have qq1189 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have qq1190 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have qq1191 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1188 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1189 qq1190)
   have qq1192 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) qq1191
   have qq1193 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1192
   have qq1194 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999 0)
   have qq1195 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 6) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1193 qq1194)
   have qq1196 := HeckeWeil.Money.Translate.rdiv qq397 (Param.h qq1)
   have qq1197 := HeckeWeil.Money.NormLemma.tr _ (qq397 * qq396) _ qq1196 (HeckeWeil.Money.NormLemma.ticomm qq397 qq396)
   have qq1198 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq1197 (HeckeWeil.Money.NormLemma.qp_nat 3)
   have qq1199 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1198 (HeckeWeil.Money.NormLemma.rpnat qq398 3)
   have qq1200 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) qq1199
   have qq1201 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1195 qq1200
   have qq1202 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have qq1203 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1202 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 5)
   have qq1204 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 6) qq1203
   have qq1205 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1201 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1204)
   have qq1206 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1205 (@HeckeWeil.Money.NormLemma.tr _ _ qq404 (@HeckeWeil.Money.NormLemma.tiass _ qq399 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq400 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm qq399 _)))
   have qq1207 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) qq1206
   have qq1208 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq1207
   have qq1209 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1208 (HeckeWeil.Money.NormLemma.ti1' qq404)
   have qq1210 := HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq414 (@HeckeWeil.Money.Translate.rpowN qq30 _) (@HeckeWeil.Money.NormLemma.tr _ _ qq414 (@HeckeWeil.Money.NormLemma.co₂ _ qq30 qq30 _ _
     (HeckeWeil.Money.NormLemma.rr qq30) (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq30 1))) qq1209
   have qq1212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 qq41)
   have qq1217 := fun (qq1213 : qq396 < 0) => have qq1216 := (fun (qq1214 : 0 ≤ qq41) => have qq1215 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq41) qq1214 :); (HeckeWeil.Money.absurdLe _ _ qq1215 qq1213 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq1216 :)
   have qq1226 := fun (qq1221 : qq398 < 0) (qq1222 : 0 ≤ qq396) => have qq1225 := (fun (qq1223 : 0 ≤ qq397) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq1222 qq1223) qq1221 :); (HeckeWeil.Money.refuteLe _ _ qq1225 :)
   have qq1232 := fun (qq1228 : 0 ≤ qq396) => have qq1231 := (fun (qq1229 : qq41 < 0) => have qq1230 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq41) qq1229 :); (HeckeWeil.Money.absurdLt _ _ qq1230 qq1228 :) :);
     (HeckeWeil.Money.refuteLt _ _ qq1231 :)
   have qq1235 := fun (qq1218 : qq41 ≤ qq397) (qq1219 : qq398 < 0) => have qq1234 := (fun (qq1220 : 0 ≤ qq396) => have qq1227 := (HeckeWeil.Money.protectCut _ qq1226 qq1219 qq1220 :); have qq1233 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.protectCut _ qq1232 qq1220) qq1218 :); (HeckeWeil.Money.badPair _ _ qq1227 qq1233 :) :); (HeckeWeil.Money.refuteLe _ _ qq1234 :)
   have qq1239 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
   have qq1240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 qq41)
   have qq1241 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr qq40)
   have qq1247 := fun (qq1242 : qq41 < 0) (qq1243 : 0 ≤ qq40) => have qq1246 := (fun (qq1244 : qq40 ≤ 0) => have qq1245 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ qq1243 qq1244) :);
     (HeckeWeil.Money.badPair _ _ qq1242 qq1245 :) :); (HeckeWeil.Money.refuteLe _ _ qq1246 :)
   have qq1248 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq40)
   have qq1253 := fun (qq1211 : ¬0 ≤ qq397 / Param.h qq1) => have qq1236 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ qq398 (@HeckeWeil.Money.NormLemma.rr _) qq1197) qq1211) :);
     have qq1237 := (HeckeWeil.Money.protectCut _ qq1217 (HeckeWeil.Money.protectCut _ qq1235 h qq1236) :); have qq1238 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1212 (@HeckeWeil.Money.payZero 1 _) qq1237 :);
     have qq1249 := (HeckeWeil.Money.protectCut _ qq1247 qq1237 qq1248 :); have qq1250 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right qq40) HeckeWeil.Money.DB.onePos
     (HeckeWeil.Money.Translate.unitP _ qq1241 qq1249) :); have qq1251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1239 qq1240 qq1250 :); have qq1252 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _
     (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) (HeckeWeil.Money.flipEq _ _ Real.log_one)) (HeckeWeil.Money.stepTL _ _ _ qq1238 qq1251) :); (HeckeWeil.Money.crash _ qq1252 :)
   have qq1254 := Real.coe_toNNReal _ (Classical.byContradiction qq1253)
   have qq1255 := @congrArg _ Prop _ _ (fun _a => qq30 ^ 2 ≤ 1 * (OfScientific.ofScientific 1 false 6 * _a ^ 4 / ParamV.P u ^ 6) :) qq1254
   have qq1256 := @congrArg _ Prop _ _ (fun _a => qq30 ^ 2 ≤ _a * (OfScientific.ofScientific 1 false 6 * NNReal.toReal (Real.toNNReal (qq397 / Param.h qq1)) ^ 4 / ParamV.P u ^ 6) :) one
   have qq1257 := @gaussian_clip_weighted _ _ qqi2 _ _ _ _ (@Meter.law_f qq1 _ _ X qqi1 m hr) (@rate_nonneg X qqi1.toWBTCone.toAxis) (ParamV.P_pos u)
   have qq1258 := HeckeWeil.Money.Translate.yes _ _ qq1210 (Eq.mp qq1255 (Eq.mp qq1256 qq1257))
   have qq1259 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq1267 := fun (qq29 : ¬qq31 ≤ qq4 / ParamV.P u) => have qq385 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq384 qq29) :); have qq1260 := (HeckeWeil.Money.protectCut _ qq566 (HeckeWeil.Money.protectCut _ qq580)
     (HeckeWeil.Money.protectCut _ qq1141) (HeckeWeil.Money.protectCut _ qq1166) qq248 qq286 qq264 qq157 qq143 qq1167 (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q)) (HeckeWeil.Money.DB.mulPP _ _ qq141 (scale_pos q)) qq221 qq1168
     (HeckeWeil.Money.DB.rpLog _ _ _ qq283 qq284) qq1170 (@HeckeWeil.Money.DB.logPosLe _ qq57 (@Real.exp_pos _) qq193) qq1171 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 624 24 2 0 rfl) qq1172 (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl) qq1173 HeckeWeil.Money.LogConst.upper Real.log_one qq1174 h (HeckeWeil.Money.Translate.yes _ _ qq1187 k) qq1258 qq393 qq385
     (@dist_nonneg X _ _ _) (@Real.log_exp _) qq1259 (HeckeWeil.Money.DB.powLog qq40 100) (HeckeWeil.Money.DB.powLog qq398 4) (Real.log_inv qq41) (Real.log_inv (ParamV.P u ^ 6 :)) (HeckeWeil.Money.DB.powLog (ParamV.P u) 6)
     (HeckeWeil.Money.DB.powLog qq30 2) (Real.log_inv qq47) (HeckeWeil.Money.DB.powLog (ParamV.P u) 2) (HeckeWeil.Money.NormLemma.rr qq323) (Real.log_inv (ParamV.P u)) :); have qq1261 := (HeckeWeil.Money.protectCut _ qq375
     (HeckeWeil.Money.DB.mulScale 99 0 qq320) (HeckeWeil.Money.NormLemma.rr qq323) qq385 qq393 (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q)) qq1260 :); have qq1262 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right qq34) _ qq329 _ (@HeckeWeil.Money.Bridge.dyadic _ qq51 qq52 (@HeckeWeil.Money.Bridge.right qq51) 1) (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q)) qq1261 :);
     have qq1263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq310 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq315 qq316) qq1262 :); have qq1264 := (HeckeWeil.Money.stepLL _ _ _ qq288 (HeckeWeil.Money.stepLL _ _ _ qq307 qq1263) :);
     have qq1265 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq249 qq266) qq1264 :); have qq1266 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq100 qq160) (HeckeWeil.Money.stepTT _ _ _ qq223 qq1265) :);
     (HeckeWeil.Money.crash _ qq1266 :)
   have qq1268 := Eq.mpr (id qq28) (Classical.byContradiction qq1267)
   have qq1269 := Eq.mpr (id qq22) (Eq.mpr (id qq24) (Eq.mpr (id qq26) qq1268))
   have qq1270 := Eq.mpr (id qq16) (Eq.mpr (id qq18) (Eq.mpr (id qq20) qq1269))
   have qq1271 := Eq.mpr (id qq10) (Eq.mpr (id qq11) (Eq.mpr (id qq13) qq1270))
   have qq1272 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have qq1273 := @covariant_swap_add_of_covariant_add _ _ _ qq1272
   have qq1274 := @Levels.dist_round_clip (gridV u q) _ _ (@CutAPI.cuts instCutAPI X qqi1) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q))
   have qq1275 := @add_le_add_left _ _ _ qq1273 _ _ qq1274 (dist (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (Levels.lo (gridV u q)) (Levels.hi (gridV u q))) (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)))
   have qq1276 := LE.le.trans qq1275 (Eq.mpr (id qq7) (Eq.mpr (id qq9) qq1271))
   have qq1277 := @dist_triangle X qqi1.toWBTCone.toPseudoMetricSpace (chargeV u q (Meter.f m qq1 r)) (clip (shift (dil qq2 (Meter.f m qq1 r)) (-cashV u q)) (Levels.lo (gridV u q)) (Levels.hi (gridV u q))) (shift (dil qq2 (Meter.f m qq1 r))
     (-cashV u q))
   exact Eq.mpr (id qq5) (LE.le.trans qq1277 qq1276))

end Chi
end OAI.NumberTheory.ShaFiniteness
