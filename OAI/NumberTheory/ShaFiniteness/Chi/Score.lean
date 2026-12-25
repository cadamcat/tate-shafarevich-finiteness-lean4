-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Slots

/-!
# Marker charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Chi
open OAI.NumberTheory.HeckeWeil.AR

variable (u : Param) (q : ℚ)

def mult := scale q * u.P * u.L

def cash := mult u q * u.P

lemma mult_pos : 0 < mult u q := by (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                     have qq3 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have qq4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq2 qq3)
                                     let qq5 : ℝ := Nat.cast (Param.r u)
                                     let qq6 := Real.log qq5
                                     have qq7 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                                     have qq8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq7
                                     have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq8
                                     have qq10 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                     have qq11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ qq10
                                     have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq11
                                     have qq13 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have qq14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                     have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq14
                                     have qq16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq15
                                     have qq17 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq16
                                     have qq18 := HeckeWeil.Money.Translate.yes _ _ qq17 (Param.r_eq u)
                                     have qq19 := HeckeWeil.Money.DB.logPosLe _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq18)
                                     have qq20 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq12 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq19
                                     have qq21 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq9 qq12 qq4) qq20
                                     let qq23 := qq6 * (qq5 ^ 100 * scale q)
                                     have qq28 := fun (qq22 : qq23 ≤ 0) (qq24 : (0 < qq5 ^ 100 * scale q :)) => have qq27 := (fun (qq25 : 0 < qq6) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.mulPP qq6 _ qq25 qq24) qq22 :);
                                       (HeckeWeil.Money.refuteLt _ _ qq27 :)
                                     have qq33 := fun (qq29 : HeckeWeil.Money.NormLemma.qp 99 0 * qq23 ≤ 0) => have qq32 := (fun (qq30 : 0 < qq23) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos qq23 _
                                       (@HeckeWeil.Money.DB.scaleSame 99 0 qq23) qq30) qq29 :); (HeckeWeil.Money.refuteLt _ _ qq32 :)
                                     have qq34 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                     have qq35 := HeckeWeil.Money.NormLemma.tr _ _ _ qq34 (HeckeWeil.Money.NormLemma.rpnat qq5 99)
                                     have qq36 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq35
                                     have qq37 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (scale q)) qq36
                                     have qq38 := HeckeWeil.Money.NormLemma.ticomm (scale q) (qq5 ^ 100 :)
                                     have qq39 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                     have qq40 := HeckeWeil.Money.NormLemma.ticomm qq6 (HeckeWeil.Money.NormLemma.qp 99 0)
                                     have qq41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq37 qq38) (HeckeWeil.Money.NormLemma.tr _ _ _ qq39 qq40)
                                     have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ qq41 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq6 _))
                                     have qq43 := HeckeWeil.Money.Translate.r_lt _ (mult u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq42
                                     have qq45 := HeckeWeil.Money.stepTL _ _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq18)
                                     have qq46 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq45) (scale_pos q)
                                     have qq48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1)
                                       (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ (HeckeWeil.Money.payLeaf 1 1 qq6)
                                     have qq49 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) qq6 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                       (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                                     have qq58 := fun (qq50 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq51 : HeckeWeil.Money.scale 10000 (Real.log
                                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq53 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq50 :); have qq54 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq51 :);
                                       have qq57 := (fun (qq52 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq55 := (HeckeWeil.Money.stepTL _ _ _ qq54 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                       (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq52) :); (HeckeWeil.Money.crash _
                                       (HeckeWeil.Money.stepTT _ _ _ qq53 qq55) :) :); (HeckeWeil.Money.refuteLe _ _ qq57 :)
                                     have qq59 := HeckeWeil.Money.protectCut _ qq58 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                     have qq60 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have qq61 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                       (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                     have qq62 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq61
                                     have qq63 := HeckeWeil.Money.NormLemma.tr _ _ _ qq62 (@HeckeWeil.Money.NormLemma.ti1' _)
                                     have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq63
                                     have qq65 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq64) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                     have qq66 := HeckeWeil.Money.Translate.yes _ _ qq65 (Param.t_big u)
                                     have qq67 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq66
                                     have qq68 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq49 qq9 (HeckeWeil.Money.DB.mulPP _ _ qq59 qq67)
                                     have qq71 := fun (qq1 : ¬0 < mult u q) => have qq44 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq43 qq1) :); have qq47 := (HeckeWeil.Money.protectCut _ qq28
                                       (HeckeWeil.Money.protectCut _ qq33 qq44) qq46 :); have qq69 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq48 qq49 qq47) qq68 :);
                                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq21 qq69) :)
                                     exact Classical.byContradiction qq71)

lemma cash_pos : 0 < cash u q := by (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                     have qq3 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have qq4 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq2 qq3)
                                     let qq5 : ℝ := Nat.cast (Param.r u)
                                     let qq6 := Real.log qq5
                                     have qq7 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                                     have qq8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq7
                                     have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq8
                                     have qq10 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                                     have qq11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ qq10
                                     have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq6) _ qq11
                                     have qq13 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                     have qq14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                     have qq15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq14
                                     have qq16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq15
                                     have qq17 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq16
                                     have qq18 := HeckeWeil.Money.Translate.yes _ _ qq17 (Param.r_eq u)
                                     have qq19 := HeckeWeil.Money.DB.logPosLe _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq18)
                                     have qq20 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq12 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq19
                                     have qq21 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq9 qq12 qq4) qq20
                                     let qq23 := qq5 ^ 100 * (qq5 ^ 100 * scale q)
                                     let qq24 := qq6 * qq23
                                     have qq29 := fun (qq22 : qq24 ≤ 0) (qq25 : 0 < qq23) => have qq28 := (fun (qq26 : 0 < qq6) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq26 qq25) qq22 :);
                                       (HeckeWeil.Money.refuteLt _ _ qq28 :)
                                     have qq34 := fun (qq30 : HeckeWeil.Money.NormLemma.qp 99 0 * qq24 ≤ 0) => have qq33 := (fun (qq31 : 0 < qq24) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos qq24 _
                                       (@HeckeWeil.Money.DB.scaleSame 99 0 qq24) qq31) qq30 :); (HeckeWeil.Money.refuteLt _ _ qq33 :)
                                     have qq35 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                     have qq36 := HeckeWeil.Money.NormLemma.tr _ _ _ qq35 (HeckeWeil.Money.NormLemma.rpnat qq5 99)
                                     have qq37 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq36
                                     have qq38 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (scale q)) qq37
                                     have qq39 := HeckeWeil.Money.NormLemma.ticomm (scale q) (qq5 ^ 100 :)
                                     have qq40 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                     have qq41 := HeckeWeil.Money.NormLemma.ticomm qq6 (HeckeWeil.Money.NormLemma.qp 99 0)
                                     have qq42 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq38 qq39) (HeckeWeil.Money.NormLemma.tr _ _ _ qq40 qq41)
                                     have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ qq42 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq6 _))
                                     have qq44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq43 qq37
                                     have qq45 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                                     have qq46 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (@HeckeWeil.Money.NormLemma.tr _ _ qq23 (@HeckeWeil.Money.NormLemma.tiass _ _ _)
                                       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) qq39))
                                     have qq47 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass qq6 _ _) qq46
                                     have qq48 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq45 qq47
                                     have qq49 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq48
                                     have qq50 := HeckeWeil.Money.Translate.r_lt _ (cash u q) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq44 qq49)
                                     have qq52 := HeckeWeil.Money.stepTL _ _ _ qq13 (HeckeWeil.Money.flipEq _ _ qq18)
                                     have qq53 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq52) (scale_pos q)
                                     have qq54 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq52) qq53
                                     have qq56 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1)
                                       (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ (HeckeWeil.Money.payLeaf 1 1 qq6)
                                     have qq57 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) qq6 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                                       (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                                     have qq66 := fun (qq58 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq59 : HeckeWeil.Money.scale 10000 (Real.log
                                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq58 :); have qq62 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                       (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq59 :);
                                       have qq65 := (fun (qq60 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq63 := (HeckeWeil.Money.stepTL _ _ _ qq62 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                       (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq60) :); (HeckeWeil.Money.crash _
                                       (HeckeWeil.Money.stepTT _ _ _ qq61 qq63) :) :); (HeckeWeil.Money.refuteLe _ _ qq65 :)
                                     have qq67 := HeckeWeil.Money.protectCut _ qq66 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                     have qq68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have qq69 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                       (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                     have qq70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq69
                                     have qq71 := HeckeWeil.Money.NormLemma.tr _ _ _ qq70 (@HeckeWeil.Money.NormLemma.ti1' _)
                                     have qq72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq71
                                     have qq73 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq72) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                     have qq74 := HeckeWeil.Money.Translate.yes _ _ qq73 (Param.t_big u)
                                     have qq75 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq74
                                     have qq76 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq57 qq9 (HeckeWeil.Money.DB.mulPP _ _ qq67 qq75)
                                     have qq79 := fun (qq1 : ¬0 < cash u q) => have qq51 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq50 qq1) :); have qq55 := (HeckeWeil.Money.protectCut _ qq29
                                       (HeckeWeil.Money.protectCut _ qq34 qq51) qq54 :); have qq77 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq56 qq57 qq55) qq76 :);
                                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq21 qq77) :)
                                     exact Classical.byContradiction qq79)

lemma has_grid : ∃ g : Levels,
    g.lo = -(2 * cash u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 :=
  Levels.exists_fine (by (set_option backward.isDefEq.respectTransparency false in
                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have qq3 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                          have qq4 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq5 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq3 qq4)
                          let qq6 : ℝ := Nat.cast (Param.r u)
                          let qq7 := Real.log qq6
                          have qq8 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)
                          have qq9 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ qq8
                          have qq10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq9
                          have qq11 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))
                          have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t)) _ qq11
                          have qq13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ qq12
                          have qq14 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                          have qq15 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                          have qq16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq15
                          have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq16
                          have qq18 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) qq17
                          have qq19 := HeckeWeil.Money.Translate.yes _ _ qq18 (Param.r_eq u)
                          have qq20 := HeckeWeil.Money.DB.logPosLe _ _ qq14 (HeckeWeil.Money.flipEq _ _ qq19)
                          have qq21 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq13 (@HeckeWeil.Money.payLeft 1 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq20
                          have qq22 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq10 qq13 qq5) qq21
                          let qq24 := qq6 ^ 100 * (qq6 ^ 100 * scale q)
                          let qq25 := qq7 * qq24
                          have qq30 := fun (qq23 : qq25 < 0) (qq26 : 0 ≤ qq24) => have qq29 := (fun (qq27 : 0 ≤ qq7) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq27 qq26) qq23 :); (HeckeWeil.Money.refuteLe _ _ qq29 :)
                          let qq32 := HeckeWeil.Money.NormLemma.qp 199 0 * qq25
                          have qq36 := fun (qq31 : qq32 < 0) => have qq35 := (fun (qq33 : 0 ≤ qq25) => have qq34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 199 0 qq25) qq33 :);
                            (HeckeWeil.Money.absurdLe _ _ qq34 qq31 :) :); (HeckeWeil.Money.refuteLe _ _ qq35 :)
                          have qq41 := fun (qq37 : 0 < -qq32) => have qq40 := (fun (qq38 : 0 ≤ qq32) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.negGe _ qq38) qq37 :); (HeckeWeil.Money.refuteLe _ _ qq40 :)
                          have qq42 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ qq42 (HeckeWeil.Money.NormLemma.rpnat qq6 99)
                          have qq44 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq43
                          have qq45 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (scale q)) qq44
                          have qq46 := HeckeWeil.Money.NormLemma.ticomm (scale q) (qq6 ^ 100 :)
                          have qq47 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq7) (HeckeWeil.Money.NormLemma.qp_nat 99)
                          have qq48 := HeckeWeil.Money.NormLemma.ticomm qq7 (HeckeWeil.Money.NormLemma.qp 99 0)
                          have qq49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq45 qq46) (HeckeWeil.Money.NormLemma.tr _ _ _ qq47 qq48)
                          have qq50 := HeckeWeil.Money.NormLemma.tr _ _ _ qq49 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ qq7 _))
                          have qq51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq50 qq44
                          have qq52 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
                          have qq53 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq7) (@HeckeWeil.Money.NormLemma.tr _ _ qq24 (@HeckeWeil.Money.NormLemma.tiass _ _ _)
                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) qq46))
                          have qq54 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass qq7 _ _) qq53
                          have qq55 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq52 qq54
                          have qq56 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) qq55
                          have qq57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq51 qq56)
                          have qq58 := HeckeWeil.Money.NormLemma.tr _ _ _ qq57 (@HeckeWeil.Money.NormLemma.tr _ _ qq32 (@HeckeWeil.Money.NormLemma.tiass' _ _ qq25) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq25 qq25
                            (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl) (@HeckeWeil.Money.NormLemma.rr qq25)))
                          have qq59 := HeckeWeil.Money.Translate.r_le (-(2 * cash u q)) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ qq58) (HeckeWeil.Money.NormLemma.rr 0)
                          have qq62 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq6 50) (HeckeWeil.Money.relax _ _ (scale_pos q))
                          have qq63 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq6 50) qq62
                          have qq64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log
                            (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))) _ (HeckeWeil.Money.payLeaf 1 1 qq7)
                          have qq65 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) qq7 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                            (nat_lit 0)) * Nat.cast u.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t)))))
                          have qq75 := fun (qq67 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq68 : HeckeWeil.Money.scale 10000 (Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq70 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq67 :);
                            have qq71 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                            (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq68 :); have qq74 := (fun (qq69 : Real.log
                            (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq72 := (HeckeWeil.Money.stepTL _ _ _ qq71 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                            (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq69) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq70 qq72) :) :); (HeckeWeil.Money.refuteLe _ _ qq74 :)
                          have qq76 := HeckeWeil.Money.protectCut _ qq75 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                          have qq77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have qq78 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                            (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have qq79 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq78
                          have qq80 := HeckeWeil.Money.NormLemma.tr _ _ _ qq79 (@HeckeWeil.Money.NormLemma.ti1' _)
                          have qq81 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq80
                          have qq82 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq81) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                          have qq83 := HeckeWeil.Money.Translate.yes _ _ qq82 (Param.t_big u)
                          have qq84 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq83
                          have qq85 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq65 qq10 (HeckeWeil.Money.DB.mulPP _ _ qq76 qq84)
                          have qq87 := fun (qq1 : ¬-(2 * cash u q) ≤ 0) => have qq60 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq59 qq1) :); have qq61 := (HeckeWeil.Money.protectCut _ qq36
                            (HeckeWeil.Money.protectCut _ qq41 qq60) :); have qq66 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq64 qq65 (HeckeWeil.Money.protectCut _ qq30 qq61 qq63) :); have qq86 := (HeckeWeil.Money.stepLT _ _ _ qq22
                            (HeckeWeil.Money.stepTT _ _ _ qq66 qq85) :); (HeckeWeil.Money.crash _ qq86 :)
                          exact Classical.byContradiction qq87)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let qq2 := scale q
                                                                      have qq3 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                                      let qq4 : ℝ := Nat.cast (Param.r u)
                                                                      have qq5 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                                                      have qq6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq5
                                                                      have qq7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq6
                                                                      have qq8 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq7
                                                                      have qq9 := HeckeWeil.Money.Translate.yes _ _ qq8 (Param.r_eq u)
                                                                      have qq10 := HeckeWeil.Money.stepTL _ _ _ qq3 (HeckeWeil.Money.flipEq _ _ qq9)
                                                                      let qq12 := (qq4 ^ 100) ^ 2
                                                                      have qq16 := fun (qq11 : qq12 ≤ 0) => have qq15 := (fun (qq13 : (0 < qq4 ^ 100 :)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 2 qq13) qq11 :);
                                                                        (HeckeWeil.Money.refuteLt _ _ qq15 :)
                                                                      let qq18 := qq12⁻¹
                                                                      have qq22 := fun (qq17 : qq18 ≤ 0) => have qq21 := (fun (qq19 : 0 < qq12) => have qq20 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq12) qq19 :);
                                                                        (HeckeWeil.Money.absurdLt _ _ qq20 qq17 :) :); (HeckeWeil.Money.refuteLt _ _ qq21 :)
                                                                      have qq28 := fun (qq23 : qq18 * qq2 ≤ 0) (qq24 : 0 < qq2) => have qq27 := (fun (qq25 : 0 < qq18) => HeckeWeil.Money.absurdLt _ _
                                                                        (HeckeWeil.Money.DB.mulPP _ _ qq25 qq24) qq23 :); (HeckeWeil.Money.refuteLt _ _ qq27 :)
                                                                      have qq29 := HeckeWeil.Money.Translate.rdiv qq2 (Param.P u ^ 2 :)
                                                                      have qq30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                                      have qq31 := HeckeWeil.Money.NormLemma.tr _ _ _ qq30 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
                                                                      have qq32 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq31
                                                                      have qq33 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq32 (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                                      have qq34 := HeckeWeil.Money.NormLemma.tr _ _ _ qq33 (HeckeWeil.Money.NormLemma.rpnat (qq4 ^ 100 :) 1)
                                                                      have qq35 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _
                                                                        (HeckeWeil.Money.Translate.rpowN (Param.P u) 2) qq34
                                                                      have qq36 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq35)
                                                                      have qq37 := HeckeWeil.Money.NormLemma.tr _ _ _ qq36 (HeckeWeil.Money.NormLemma.ticomm qq2 qq18)
                                                                      have qq38 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ qq29 qq37)
                                                                      have qq43 := fun (qq1 : (¬0 < qq2 / Param.P u ^ 2 :)) => have qq39 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq38 qq1) :);
                                                                        have qq40 := (HeckeWeil.Money.protectCut _ qq28 qq39 (scale_pos q) :); have qq41 := (HeckeWeil.Money.protectCut _ qq16 (HeckeWeil.Money.protectCut _ qq22 qq40) :);
                                                                        (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq10) qq41 :)
                                                                      exact Classical.byContradiction qq43))

def grid := (has_grid u q).choose

lemma lo : (grid u q).lo = -(2 * cash u q) := (has_grid u q).choose_spec.1

lemma hi : (grid u q).hi = 0 := (has_grid u q).choose_spec.2.1

lemma mesh : (grid u q).mesh ≤ scale q / u.P ^ 2 := (has_grid u q).choose_spec.2.2

def pull (t : ℝ) : ℝ := (t + cash u q) / mult u q

universe v
variable {X : Type v} [Flags X]

def charge (x : X) := (grid u q).round (shift (dil (mult u q) x) (-cash u q))

lemma supports_charge (x : X) : (grid u q).Supports (charge u q x) :=
  (grid u q).supports_round _

lemma cut_charge (x : X) (i : Fin (grid u q).n) :
    cut (charge u q x) (grid u q i.succ) = cut x (pull u q (grid u q i.succ)) := by
  rw [charge, Levels.cut_round, cut_shift, cut_dil (mult_pos ..), sub_neg_eq_add]
  rfl

lemma near [FlagTheory.{v}] {α : Type*} (m : Meter X) {r : TapeBits → α} (hr : Balanced r)
    (h : u.h ≤ Real.log (Nat.card α)) (k : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h)
    (one : rate X = 1) :
    dist (shift (charge u q (m.f u r)) (cash u q))
        (dil (mult u q) (m.f u r)) ≤ scale q / u.P := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq1 := mult u q
   have qq2 := @dist_shift_left X qqi1.toWBTCone.toAxial (charge u q (Meter.f m u r)) (dil qq1 (Meter.f m u r)) (cash u q)
   let qq3 := scale q
   have qq4 := @congrArg _ Prop _ _ (fun _a => _a ≤ qq3 / Param.P u) qq2
   let qq5 := Levels.mesh (grid u q)
   have qq6 := @congrArg _ Prop _ _ (fun _a => √(rate X) * qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) _a (Levels.hi (grid u q))) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) (lo u q)
   have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq8 := @congrArg _ Prop _ _ (fun _a => √(rate X) * qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (-(2 * cash u q)) _a) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) (hi u q)
   have qq9 := @congrArg _ Prop _ _ (fun _a => √_a * qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (-(2 * cash u q)) 0) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) one
   have qq10 := @congrArg _ Prop _ _ (fun _a => _a * qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (-(2 * cash u q)) 0) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) Real.sqrt_one
   have qq11 := @one_mul ℝ instMulZeroOneClassOfSemiring.toMulOneClass qq5
   have qq12 := @congrArg _ Prop _ _ (fun _a => _a + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (-(2 * cash u q)) 0) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) qq11
   have qq13 := (by linarith : (-(2 * (qq1 * Param.P u)) = qq1 * -Param.P u + -(qq1 * Param.P u)))
   have qq14 := @id (-(2 * cash u q) = qq1 * -Param.P u + -cash u q) qq13
   have qq15 := @congrArg _ Prop _ _ (fun _a => qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) _a 0) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) qq14
   have qq16 := (by norm_num : (0 = qq1 * Param.P u + -(qq1 * Param.P u)))
   have qq17 := @congrArg _ Prop _ _ (fun _a => qq5 + dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (qq1 * -Param.P u + -cash u q) _a) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) (@id
     (0 = qq1 * Param.P u + -cash u q) qq16)
   have qq18 := @shift_clip X qqi1.toWBTCone.toShiftLat (dil qq1 (Meter.f m u r)) (qq1 * -Param.P u) (qq1 * Param.P u) (-cash u q)
   have qq19 := @congrArg _ Prop _ _ (fun _a => qq5 + dist _a (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) (Eq.symm qq18)
   have qq20 := @dil_clip X qqi1.toWBTCone _ (LT.lt.le (mult_pos u q)) (Meter.f m u r) (-Param.P u) (Param.P u)
   have qq21 := @congrArg _ Prop _ _ (fun _a => qq5 + dist (shift _a (-cash u q)) (shift (dil qq1 (Meter.f m u r)) (-cash u q)) ≤ qq3 / Param.P u) (Eq.symm qq20)
   have qq22 := @dist_shift X qqi1.toWBTCone.toAxial (dil qq1 (clip (Meter.f m u r) (-Param.P u) (Param.P u))) (dil qq1 (Meter.f m u r)) (-cash u q)
   have qq23 := @congrArg _ Prop _ _ (fun _a => qq5 + _a ≤ qq3 / Param.P u) qq22
   have qq24 := @dist_dil X qqi1.toWBTCone.toAxialCone.toCone _ (LT.lt.le (mult_pos u q)) (clip (Meter.f m u r) (-Param.P u) (Param.P u)) (Meter.f m u r)
   have qq25 := @congrArg _ Prop _ _ (fun _a => qq5 + _a ≤ qq3 / Param.P u) qq24
   have qq26 := @dist_comm X qqi1.toWBTCone.toPseudoMetricSpace (clip (Meter.f m u r) (-Param.P u) (Param.P u)) (Meter.f m u r)
   have qq27 := @congrArg _ Prop _ _ (fun _a => qq5 + qq1 * _a ≤ qq3 / Param.P u) qq26
   let qq29 := dist (Meter.f m u r) (clip (Meter.f m u r) (-Param.P u) (Param.P u))
   let qq30 := qq5 + qq1 * qq29
   let qq31 : ℝ := Nat.cast (Param.r u)
   let qq32 := qq31 ^ 100
   let qq33 := Real.log qq32
   let qq34 := HeckeWeil.Money.scale 3466 qq33
   let qq35 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq34
   let qq36 := Real.log qq32⁻¹
   let qq37 := qq32⁻¹ * qq3
   let qq38 := Real.log qq37
   let qq39 := HeckeWeil.Money.scale 1733 qq38
   let qq40 := qq35 + (HeckeWeil.Money.scale 1733 qq36 + qq39)
   let qq41 := Real.log qq31
   have qq42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1) _
     (HeckeWeil.Money.payLeaf 0 173300 qq41)
   have qq43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq42
   let qq44 := Real.log qq3
   let qq45 := Real.log qq41
   let qq46 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq45
   let qq47 := HeckeWeil.Money.scale 1733 qq44 + qq46
   let qq48 := qq32 ^ 2
   let qq49 := Real.log qq48
   let qq50 := HeckeWeil.Money.scale 1733 qq49
   let qq51 := qq48⁻¹
   let qq52 := Real.log qq51
   let qq53 := qq50 + HeckeWeil.Money.scale 1733 qq52
   let qq54 := qq47 + qq53
   let qq55 := qq51 * qq3
   let qq56 := Real.log qq55
   let qq57 := HeckeWeil.Money.scale 1733 qq56 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq58 : ℝ := Nat.cast u.t
   let qq59 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq58
   let qq60 := Real.log qq59
   let qq61 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq60
   let qq62 := Real.log qq58
   let qq63 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq62
   let qq64 := qq63 + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq65 := qq61 + qq64
   let qq66 := qq57 + qq65
   let qq67 := qq54 + qq66
   have qq68 := HeckeWeil.Money.payLeft _ _ _ qq67 _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq43)
   let qq69 := HeckeWeil.Money.scale 0 qq41
   let qq70 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq69
   let qq71 := qq70 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq72 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + HeckeWeil.Money.scale 173300 qq41
   let qq73 := qq72 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq40
   have qq74 := HeckeWeil.Money.payScale 1733 100 (qq71 + qq40 + qq67) (qq73 + qq67) qq41 qq68
   have qq75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 3466 1733 qq33)
   have qq76 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 qq36 + qq39) _ qq75
   have qq77 := HeckeWeil.Money.payLeft _ _ _ qq67 _ (HeckeWeil.Money.payRight _ _ _ qq71 _ qq76)
   have qq78 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq31 100)
   have qq79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 5199 1733 qq33)
   have qq80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 qq36 + qq39) _ qq79
   have qq81 := HeckeWeil.Money.payLeft _ _ _ qq67 _ (HeckeWeil.Money.payRight _ _ _ qq71 _ qq80)
   have qq82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log 1) + HeckeWeil.Money.scale 6932 qq33) _ (@HeckeWeil.Money.payLeft 1733 _ _ qq39 qq36 (@HeckeWeil.Money.payLeaf 1733 1733 qq36))
   have qq83 := HeckeWeil.Money.payLeft _ _ _ qq67 _ (HeckeWeil.Money.payRight _ _ _ qq71 _ qq82)
   have qq84 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq81) qq83 (HeckeWeil.Money.flipEq _ _ (Real.log_inv qq32))
   have qq85 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq74 qq77 qq78) qq84
   let qq86 := HeckeWeil.Money.scale 3466 qq36 + qq39
   have qq87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 3466 3466 qq33)
   have qq88 := HeckeWeil.Money.payRight _ _ _ qq71 _ (HeckeWeil.Money.payLeft _ _ _ qq86 _ qq87)
   let qq89 := qq35 + qq86
   let qq90 := qq71 + qq89
   have qq91 := HeckeWeil.Money.payScale 1733 2 (qq90 + qq67) (qq71 + (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log 1) + HeckeWeil.Money.scale 6932 qq33 + qq86) + qq67) qq33 (HeckeWeil.Money.payLeft _ _ _ qq67 _ qq88)
   have qq92 := HeckeWeil.Money.payLeft _ _ _ qq66 _ (@HeckeWeil.Money.payRight 1733 qq53 _ qq47 qq49 (@HeckeWeil.Money.payLeft 1733 qq50 _ _ qq49 (@HeckeWeil.Money.payLeaf 1733 1733 qq49)))
   have qq93 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq32 2)
   have qq94 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq91 (HeckeWeil.Money.payRight _ _ _ qq90 _ qq92) qq93
   have qq95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 qq49) _ (HeckeWeil.Money.payLeaf 0 1733 qq52)
   have qq96 := HeckeWeil.Money.payLeft _ _ _ qq66 _ (HeckeWeil.Money.payRight _ _ _ qq47 _ qq95)
   have qq97 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq52) _ (HeckeWeil.Money.payLeaf 1733 1733 qq49)
   have qq98 := HeckeWeil.Money.payLeft _ _ _ qq66 _ (HeckeWeil.Money.payRight _ _ _ qq47 _ qq97)
   have qq99 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq98)
   have qq100 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq96) qq99 (@HeckeWeil.Money.weakenEq qq52 _ (@Real.log_inv qq48))
   have qq101 := HeckeWeil.Money.stepLL _ _ _ qq85 (HeckeWeil.Money.stepLL _ _ _ qq94 qq100)
   have qq102 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq102)
   let qq104 := qq50 + HeckeWeil.Money.scale 0 qq52
   let qq105 := qq47 + qq104
   let qq106 := qq105 + qq66
   have qq107 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq103)
   let qq108 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + qq69
   let qq109 := qq108 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq110 := qq109 + qq89
   let qq111 := qq110 + qq106
   have qq112 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq111 (qq90 + qq106) 1 qq107
   have qq113 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq113
   have qq115 := HeckeWeil.Money.payLeft _ _ _ qq89 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq114)
   have qq116 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1 qq111 (qq108 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq89 + qq106) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq115)
   have qq117 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq112 qq116 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq118 := HeckeWeil.Money.payRight _ _ _ qq57 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq64 _ qq61 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq63 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 _)))
   have qq119 := HeckeWeil.Money.payRight _ _ _ qq110 _ (HeckeWeil.Money.payRight _ _ _ qq105 _ qq118)
   have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq115) qq119 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have qq121 := HeckeWeil.Money.payRight _ _ _ qq109 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq35 _ qq86 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ qq34 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 58970934187398635718202819467925431045324800 _)))
   let qq122 := qq61 + (qq63 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq123 := qq57 + qq122
   have qq124 := HeckeWeil.Money.payLeft _ _ _ (qq105 + qq123) _ qq121
   have qq125 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _) qq124 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   let qq126 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq34
   have qq127 := HeckeWeil.Money.payRight _ _ _ qq126 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq39 qq36 (@HeckeWeil.Money.payLeaf 1733 1733 qq36))
   let qq128 := HeckeWeil.Money.scale 0 qq44 + qq46 + qq104
   let qq129 := qq128 + qq123
   have qq130 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (HeckeWeil.Money.payRight _ _ _ qq109 _ qq127)
   have qq131 := HeckeWeil.Money.payLeft _ _ _ qq123 _ (@HeckeWeil.Money.payLeft 1733 _ qq47 qq104 qq44 (@HeckeWeil.Money.payLeft 1733 _ _ qq46 qq44 (@HeckeWeil.Money.payLeaf 0 1733 qq44)))
   have qq132 := HeckeWeil.Money.payRight _ _ _ (qq109 + (qq126 + qq86)) _ qq131
   have qq133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 qq36) _ (HeckeWeil.Money.payLeaf 1733 1733 qq38)
   have qq134 := HeckeWeil.Money.payRight _ _ _ qq109 _ (HeckeWeil.Money.payRight _ _ _ qq126 _ qq133)
   have qq135 := HeckeWeil.Money.DB.rpPos _ qq58 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq136 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq58)
   have qq137 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq136
   have qq138 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq137
   have qq139 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq31) qq138
   have qq140 := HeckeWeil.Money.Translate.yes _ _ qq139 (Param.r_eq u)
   have qq141 := HeckeWeil.Money.stepTL _ _ _ qq135 (HeckeWeil.Money.flipEq _ _ qq140)
   have qq142 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq32) (HeckeWeil.Money.DB.evenPos _ 100 qq141)
   have qq143 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q))
   have qq144 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq130 qq132) (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq134) (HeckeWeil.Money.flipEq _ _ qq143)
   have qq145 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq117 qq120) (HeckeWeil.Money.stepLL _ _ _ qq125 qq144)
   have qq146 := HeckeWeil.Money.payRight _ _ _ qq128 _ (@HeckeWeil.Money.payLeft 1733 _ qq57 qq122 qq56 (@HeckeWeil.Money.payLeft 1733 _ _ _ qq56 (@HeckeWeil.Money.payLeaf 0 1733 qq56)))
   let qq147 := HeckeWeil.Money.scale 1733 qq36 + HeckeWeil.Money.scale 3466 qq38
   let qq148 := qq126 + qq147
   let qq149 := qq109 + qq148
   let qq150 := HeckeWeil.Money.scale 0 qq56
   let qq151 := qq150 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq152 := qq151 + qq122
   have qq153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq44 + qq46) _ (@HeckeWeil.Money.payRight 1733 _ _ qq50 qq52 (HeckeWeil.Money.payLeaf 0 1733 qq52))
   have qq154 := HeckeWeil.Money.payRight _ _ _ qq149 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq153)
   have qq155 := HeckeWeil.Money.payLeft _ _ _ qq152 _ (@HeckeWeil.Money.payLeft 1733 _ qq47 qq53 qq44 (@HeckeWeil.Money.payLeft 1733 _ _ qq46 qq44 (@HeckeWeil.Money.payLeaf 0 1733 qq44)))
   have qq156 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq154 (HeckeWeil.Money.payRight _ _ _ qq149 _ qq155)
   have qq157 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.evenPos _ 100 qq141)
   have qq158 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq48) qq157
   have qq159 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq158 (scale_pos q))
   have qq160 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq146) qq156 (HeckeWeil.Money.weakenEq _ _ qq159)
   have qq161 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 58970934187398635718202819467925431045324800 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq162 := HeckeWeil.Money.payLeft _ _ _ (qq61 + (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq150 _ qq161)
   have qq163 := HeckeWeil.Money.payRight _ _ _ qq149 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq162)
   have qq164 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800 qq62
   have qq165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq164
   have qq166 := HeckeWeil.Money.payRight _ _ _ qq151 _ (HeckeWeil.Money.payRight _ _ _ qq61 _ qq165)
   have qq167 := HeckeWeil.Money.payRight _ _ _ qq149 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq166)
   let qq168 := qq150 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq169 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq60
   have qq170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq169
   have qq171 := HeckeWeil.Money.payRight _ _ _ qq54 _ (HeckeWeil.Money.payRight _ _ _ qq168 _ qq170)
   have qq172 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have qq182 := fun (qq173 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq174 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq176 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq173 :);
     have qq177 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq174 :); have qq181 := (fun (qq175 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have qq179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq178 qq175 :);
     have qq180 := (HeckeWeil.Money.stepTT _ _ _ qq176 (HeckeWeil.Money.stepTT _ _ _ qq177 qq179) :); (HeckeWeil.Money.crash _ qq180 :) :); (HeckeWeil.Money.refuteLt _ _ qq181 :)
   have qq183 := HeckeWeil.Money.protectCut _ qq182 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq184 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq172 2) HeckeWeil.Money.DB.onePos qq183
   have qq185 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq187 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq186
   have qq188 := HeckeWeil.Money.NormLemma.tr _ _ _ qq187 (@HeckeWeil.Money.NormLemma.ti1' _)
   have qq189 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq188
   have qq190 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq189) (HeckeWeil.Money.NormLemma.rr qq58)
   have qq191 := HeckeWeil.Money.Translate.yes _ _ qq190 (Param.t_big u)
   have qq192 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq191
   have qq193 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq184 qq192)
   have qq194 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq163 qq167) (HeckeWeil.Money.payRight _ _ _ qq149 _ qq171) (HeckeWeil.Money.flipEq _ _ qq193)
   have qq195 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq195
   have qq197 := HeckeWeil.Money.payLeft _ _ _ qq148 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq196)
   let qq198 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq60
   let qq199 := qq54 + (qq168 + (qq198 + (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   let qq200 := qq108 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq148 + qq199
   have qq201 := HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 10000 qq200 (qq149 + qq199) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq197)
   have qq202 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1
   have qq203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq202)
   have qq204 := HeckeWeil.Money.payLeft _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq148 _ qq203)
   let qq205 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq69
   let qq206 := qq205 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq207 := qq206 + qq148
   have qq208 := HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 6932 qq200 (qq207 + qq199) 1 qq204
   have qq209 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq201 qq208 HeckeWeil.Money.LogConst.upper
   have qq210 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq62) _ qq210
   have qq212 := HeckeWeil.Money.payRight _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq198 _ qq211)
   have qq213 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq212)
   have qq214 := HeckeWeil.Money.payRight _ _ _ qq54 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq168 qq62 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ qq64 qq198 qq62
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ qq63 _ qq62 qq164)))
   have qq215 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq213 (HeckeWeil.Money.payRight _ _ _ qq207 _ qq214) (@HeckeWeil.Money.DB.logPosLe _ qq58 (@Real.exp_pos _) qq191)
   have qq216 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq160 qq194) (HeckeWeil.Money.stepTL _ _ _ qq209 qq215)
   have qq217 := HeckeWeil.Money.payRight _ _ _ qq206 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ qq126 qq147 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ _ qq34 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _)))
   let qq218 := qq198 + qq64
   let qq219 := qq54 + (qq168 + qq218)
   let qq220 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log 1) + qq34 + qq147
   have qq221 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq221
   have qq223 := HeckeWeil.Money.payLeft _ _ _ qq220 _ (HeckeWeil.Money.payRight _ _ _ qq205 _ qq222)
   let qq224 := qq205 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq225 := qq224 + qq220
   have qq226 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1 (qq206 + qq220 + qq219) (qq225 + qq219) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq219 _ qq223)
   have qq227 := HeckeWeil.Money.payRight _ _ _ qq54 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 qq168 _ qq218 _
     (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ _ qq150 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _)))
   have qq228 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq226 (HeckeWeil.Money.payRight _ _ _ qq225 _ qq227)
   have qq234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have qq238 := fun (qq229 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq230 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq232 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq229 :);
     have qq233 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
     (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq230 :); have qq237 := (fun (qq231 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have qq235 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq234 qq231 :);
     have qq236 := (HeckeWeil.Money.stepTT _ _ _ qq232 (HeckeWeil.Money.stepTL _ _ _ qq233 qq235) :); (HeckeWeil.Money.crash _ qq236 :) :); (HeckeWeil.Money.refuteLe _ _ qq237 :)
   have qq239 := HeckeWeil.Money.protectCut _ qq238 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq240 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq172 1) HeckeWeil.Money.DB.onePos qq239
   have qq241 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq219 _ qq217) qq228 qq240
   have qq242 := HeckeWeil.Money.payRight _ _ _ qq54 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 qq151 _ qq218 _
     (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ _ qq150 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _)))
   have qq243 := HeckeWeil.Money.payRight _ _ _ qq224 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ qq35 qq147 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ _ qq34 _
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _)))
   have qq244 := HeckeWeil.Money.payLeft _ _ _ (qq54 + (qq151 + qq218)) _ qq243
   have qq253 := fun (qq245 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq246 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq248 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq245 :);
     have qq249 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq246 :); have qq252 := (fun (qq247 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq250 := (HeckeWeil.Money.stepTL _ _ _ qq249
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq247) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq248 qq250) :) :); (HeckeWeil.Money.refuteLe _ _ qq252 :)
   have qq254 := HeckeWeil.Money.protectCut _ qq253 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq255 := HeckeWeil.Money.Bridge.cmpLt _ _ _ qq172 _ _ _ (HeckeWeil.Money.Bridge.right 1) qq184 qq254
   have qq256 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq242) qq244 qq255
   let qq257 := qq35 + qq147
   let qq258 := qq224 + qq257
   have qq259 := HeckeWeil.Money.payRight _ _ _ qq258 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq54 qq60 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq65 qq218 qq151 qq60
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq61 qq198 qq64 qq60 qq169)))
   let qq260 := qq151 + qq65
   have qq261 := HeckeWeil.Money.payLeft _ _ _ qq260 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq47 _ qq53 qq45 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq46 _ _ qq45
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq45)))
   let qq263 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq58)
   have qq266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq263) _ (HeckeWeil.Money.payLeaf 0 1 qq59)
   have qq267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq266
   have qq268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq59) _ (HeckeWeil.Money.payLeaf 1 1 qq263)
   have qq269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq268
   have qq274 := fun (qq262 : qq263 = qq59) (qq264 : qq263 ≤ qq41) => have qq270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq267 qq269 (HeckeWeil.Money.flipEq _ _ qq262) :); have qq273 := (fun (qq265 : qq41 < qq59) =>
     have qq271 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq263 qq41 qq269 (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq264) (@HeckeWeil.Money.payLt 0 _ _ _ qq41 qq59
     (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq267 qq265) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq270 qq271) :) :); (HeckeWeil.Money.refuteLt _ _ qq273 :)
   have qq275 := HeckeWeil.Money.NormLemma.ticomm qq58 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq276 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq277 := HeckeWeil.Money.DB.logPosLe _ _ qq135 (HeckeWeil.Money.flipEq _ _ qq140)
   have qq278 := HeckeWeil.Money.protectCut _ qq274 (HeckeWeil.Money.DB.rpLog _ _ _ qq275 qq276) qq277
   have qq279 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq59) _ _ _ (HeckeWeil.Money.Bridge.right qq41) (HeckeWeil.Money.DB.mulPP _ _ qq184 qq192) qq278
   have qq280 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq259 (HeckeWeil.Money.payRight _ _ _ qq258 _ qq261) qq279
   have qq281 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
   have qq282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq281)
   let qq283 := HeckeWeil.Money.scale 1733 qq44 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq45 + qq53
   let qq284 := qq283 + qq260
   have qq285 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (HeckeWeil.Money.payLeft _ _ _ qq257 _ qq282)
   have qq286 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ _ qq45 qq261) qq285
   have qq287 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 7548279575987025371929960891894455173801574400
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq287
   have qq289 := HeckeWeil.Money.payLeft _ _ _ qq257 _ (HeckeWeil.Money.payRight _ _ _ qq205 _ qq288)
   let qq290 := qq258 + qq284
   have qq291 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 qq290 (qq205 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq257 + qq284) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq284 _ qq289)
   have qq292 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq286 (HeckeWeil.Money.payNeg _ _ _ _ qq291)
   let qq293 := qq54 + qq260
   let qq294 := qq45 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq295 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (qq70 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq257 + qq293) qq290 qq294 qq292
   have qq296 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq41) 128 (@HeckeWeil.Money.Bridge.pay _ qq59 qq60 (HeckeWeil.Money.Bridge.right qq59) _ qq41 qq45 (HeckeWeil.Money.Bridge.right qq41)
     (HeckeWeil.Money.DB.mulPP _ _ qq184 qq192) qq278)
   have qq297 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq295 (@HeckeWeil.Money.payLeft 173300 _ _ qq293 qq41 (@HeckeWeil.Money.payLeft 173300 _ _ qq257 qq41 (@HeckeWeil.Money.payLeft 173300 qq70 qq72 _ qq41 qq42))) qq296
   have qq298 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 1733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq298
   have qq300 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq299)
   let qq301 := qq72 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq302 := HeckeWeil.Money.payScale 1733 1 (qq301 + qq40 + qq293) (qq73 + qq293) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq293 _ qq300)
   have qq303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1733 qq56)
   have qq304 := HeckeWeil.Money.payRight _ _ _ qq54 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq303)
   have qq305 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq302 (HeckeWeil.Money.payRight _ _ _ qq73 _ qq304)
   let qq307 := qq32 * qq3
   let qq308 := qq41 * qq307
   let qq309 := qq29 * qq308
   let qq310 := HeckeWeil.Money.NormLemma.qp 99 0 * qq309
   let qq312 := qq5 + qq310
   let qq318 := HeckeWeil.Money.scale 2 qq55
   let qq319 := HeckeWeil.Money.scale 2 qq312
   let qq320 := HeckeWeil.Money.scale 2 qq37 + qq318
   let qq321 := qq319 + qq320
   let qq322 := HeckeWeil.Money.scale 2 qq5
   let qq323 := HeckeWeil.Money.scale 200 qq309
   have qq324 := HeckeWeil.Money.payRight _ _ _ qq323 _ (HeckeWeil.Money.payLeaf 0 2 qq310)
   have qq325 := HeckeWeil.Money.payLeft _ _ _ qq321 _ (HeckeWeil.Money.payRight _ _ _ qq322 _ qq324)
   let qq326 := HeckeWeil.Money.scale 0 qq310
   let qq327 := qq322 + (qq323 + qq326) + qq321
   let qq328 := HeckeWeil.Money.scale 2 qq310
   let qq329 := qq322 + (qq323 + qq328)
   have qq330 := HeckeWeil.Money.payScale 2 1 qq327 (qq329 + qq321) qq310 qq325
   have qq331 := HeckeWeil.Money.payLeft _ _ _ qq321 _ (@HeckeWeil.Money.payRight 200 _ _ qq322 qq309 (@HeckeWeil.Money.payLeft 200 qq323 _ qq326 qq309 (@HeckeWeil.Money.payLeaf 200 200 qq309)))
   let qq332 := HeckeWeil.Money.scale 400 qq309
   have qq333 := HeckeWeil.Money.payScale 2 100 qq327 (qq322 + (qq332 + qq326) + qq321) qq309 qq331
   have qq335 := HeckeWeil.Money.payLeft _ _ _ (qq332 + qq326) _ (HeckeWeil.Money.payLeaf 2 2 qq5)
   have qq336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq312 + qq320) _ qq335
   have qq337 := HeckeWeil.Money.payRight _ _ _ qq332 _ (HeckeWeil.Money.payLeaf 0 2 qq310)
   have qq338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq5) _ qq337
   have qq339 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq312 + qq320) _ qq338
   let qq341 := qq332 + qq328
   have qq342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq312) _ (@HeckeWeil.Money.payLeft 2 _ _ qq318 qq37 (@HeckeWeil.Money.payLeaf 0 2 qq37))
   have qq343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq5 + qq341) _ qq342
   let qq346 := qq322 + qq341
   have qq347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq37) _ (HeckeWeil.Money.payLeaf 2 2 qq55)
   have qq348 := HeckeWeil.Money.payRight _ _ _ qq346 _ (HeckeWeil.Money.payRight _ _ _ qq319 _ qq347)
   let qq350 := HeckeWeil.Money.scale 4 qq55
   have qq351 := HeckeWeil.Money.payLeft _ _ _ qq350 _ (HeckeWeil.Money.payLeaf 0 1 qq37)
   have qq352 := HeckeWeil.Money.payRight _ _ _ qq346 _ (HeckeWeil.Money.payRight _ _ _ qq319 _ qq351)
   let qq354 := HeckeWeil.Money.scale 1 qq37
   let qq355 := qq319 + (qq354 + qq350)
   have qq356 := HeckeWeil.Money.payLeft _ _ _ qq355 _ (@HeckeWeil.Money.payRight 200 _ qq341 qq322 qq309 (@HeckeWeil.Money.payLeft 200 qq323 qq332 qq328 qq309 (@HeckeWeil.Money.payLeaf 200 200 qq309)))
   let qq358 := qq319 + (qq354 + qq318)
   have qq359 := HeckeWeil.Money.payScale 1 2 (qq329 + qq358) (qq329 + qq355) qq55 (@HeckeWeil.Money.payRight 2 _ qq355 qq329 qq55 (@HeckeWeil.Money.payRight 2 _ _ qq319 qq55 (@HeckeWeil.Money.payRight 2 qq318 qq350 qq354 qq55
     (HeckeWeil.Money.payLeaf 2 2 qq55))))
   have qq360 := HeckeWeil.Money.payRight _ _ _ qq329 _ (@HeckeWeil.Money.payRight 1 _ qq320 qq319 qq37 (@HeckeWeil.Money.payLeft 1 qq354 _ qq318 qq37 (@HeckeWeil.Money.payLeaf 1 1 qq37)))
   have qq365 := fun (qq306 : HeckeWeil.Money.scale 1 qq310 = HeckeWeil.Money.scale 100 qq309) (qq311 : qq312 = qq312) (qq313 : qq37 < qq312) (qq314 : qq5 ≤ qq55) (qq315 : 0 < qq37) (qq316 : qq309 ≤ 0) =>
     have qq334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq330 qq333 (@HeckeWeil.Money.weakenEq _ _ qq306) :); have qq340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq321 _ qq312
     (@HeckeWeil.Money.payLeft 2 _ qq319 qq320 qq312 (@HeckeWeil.Money.payLeaf 0 2 qq312))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq336 qq339) (HeckeWeil.Money.weakenEq _ _ qq311) :); have qq344 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq343
     (@HeckeWeil.Money.payRight 2 _ _ _ qq312 (@HeckeWeil.Money.payLeft 2 _ qq319 _ qq312 (@HeckeWeil.Money.payLeaf 0 2 qq312))) qq313 :); have qq345 := (HeckeWeil.Money.stepLT _ _ _ qq334 (HeckeWeil.Money.stepLT _ _ _ qq340 qq344) :);
     have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ qq5 (@HeckeWeil.Money.payLeft 2 qq322 _ qq341 qq5 (HeckeWeil.Money.payLeaf 2 2 qq5))) qq348 qq314 :); have qq353 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 1 _) qq352 qq315 :); have qq357 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq356 (@HeckeWeil.Money.payZero 200 _) qq316 :); have qq364 := (fun (qq317 : qq318 < qq37) =>
     have qq361 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq359 qq360 qq317 :); have qq362 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq349 qq353) (HeckeWeil.Money.stepLT _ _ _ qq357 qq361) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepTT _ _ _ qq345 qq362) :) :); (HeckeWeil.Money.refuteLt _ _ qq364 :)
   have qq366 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq31) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have qq367 := HeckeWeil.Money.NormLemma.tr _ _ _ qq366 (HeckeWeil.Money.NormLemma.rpnat qq31 99)
   have qq368 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq31 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq367
   have qq369 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq368
   have qq370 := HeckeWeil.Money.NormLemma.tr _ _ _ qq369 (HeckeWeil.Money.NormLemma.ticomm qq3 qq32)
   have qq371 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq41) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have qq372 := HeckeWeil.Money.NormLemma.ticomm qq41 (HeckeWeil.Money.NormLemma.qp 99 0)
   have qq373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq370 (HeckeWeil.Money.NormLemma.tr _ _ _ qq371 qq372)
   have qq374 := HeckeWeil.Money.NormLemma.tr _ _ _ qq373 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq307 _) (@HeckeWeil.Money.NormLemma.tiass _ qq41 qq307))
   have qq375 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq374 (HeckeWeil.Money.NormLemma.rr qq29)
   have qq376 := HeckeWeil.Money.NormLemma.tr _ _ _ qq375 (@HeckeWeil.Money.NormLemma.tr _ _ qq310 (@HeckeWeil.Money.NormLemma.tiass _ qq308 qq29) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq309 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm qq308 qq29)))
   have qq377 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq376
   have qq378 := HeckeWeil.Money.NormLemma.tr _ (qq3 * (Param.X u ^ 100)⁻¹ :) _ (HeckeWeil.Money.Translate.rdiv qq3 (Param.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ qq37 (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _
     (HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.co _ _ qq32 qq368)) (@HeckeWeil.Money.NormLemma.ticomm qq3 _))
   have qq379 := HeckeWeil.Money.Translate.r_le qq30 _ _ _ qq377 qq378
   have qq381 := HeckeWeil.Money.Translate.rdiv qq3 (Param.P u ^ 2 :)
   have qq382 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 2) (@HeckeWeil.Money.NormLemma.tr _ _ qq48
     (@HeckeWeil.Money.NormLemma.co₂ _ _ qq32 _ _ qq368 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq32 1))
   have qq383 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq382)
   have qq384 := HeckeWeil.Money.NormLemma.tr _ _ _ qq383 (HeckeWeil.Money.NormLemma.ticomm qq3 qq51)
   have qq385 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.tr _ _ _ qq381 qq384)
   have qq386 := HeckeWeil.Money.Translate.yes _ _ qq385 (mesh u q)
   let qq389 := qq32 ^ 6
   let qq390 := qq41⁻¹
   let qq391 := Real.log (Nat.cast (Nat.card α))
   let qq392 := qq390 * qq391
   let qq393 := qq392 ^ 4
   let qq394 := qq389⁻¹ * qq393
   let qq395 := Real.log qq394
   let qq396 := Real.log qq389⁻¹
   let qq397 := Real.log qq393
   let qq398 := HeckeWeil.Money.NormLemma.qp 999999 0 * qq394
   let qq399 := Real.log qq398
   let qq400 := (HeckeWeil.Money.NormLemma.qp 99 0 * qq41) ^ HeckeWeil.Money.NormLemma.qp 0 999
   let qq401 := qq400 * qq41
   let qq402 := Real.log qq401
   let qq403 := Real.log qq400
   let qq404 := Real.log qq392
   let qq405 := Real.log qq390
   let qq406 := Real.log qq391
   let qq407 := qq29 ^ 2
   let qq408 := Real.log qq407
   let qq409 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * qq41)
   let qq410 := Real.log qq310
   let qq411 := Real.log qq309
   let qq412 := Real.log qq308
   let qq413 := Real.log qq307
   let qq414 := Real.log qq29
   let qq415 := qq36 + qq44
   let qq416 := qq33 + qq44
   let qq417 := HeckeWeil.Money.scale 4 qq404
   let qq418 := Real.log qq389
   let qq419 := HeckeWeil.Money.scale 2 qq414
   let qq420 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq410
   have qq470 := fun (qq465 : 0 < qq308) (qq466 : 0 ≤ qq307) => have qq469 := (fun (qq467 : qq41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq467 qq466) qq465 :); (HeckeWeil.Money.refuteLe _ _ qq469 :)
   have qq476 := fun (qq471 : 0 < qq309) (qq472 : 0 ≤ qq29) => have qq475 := (fun (qq473 : qq308 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq472 qq473) qq471 :); (HeckeWeil.Money.refuteLe _ _ qq475 :)
   have qq482 := HeckeWeil.Money.payRight _ _ _ qq54 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ qq168 qq218 _
     (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ _ qq150 _
     (@HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _)))
   have qq483 := HeckeWeil.Money.payRight _ _ _ qq206 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 qq126 _ qq147 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _ _ qq34 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 _)))
   let qq484 := qq150 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq485 := HeckeWeil.Money.payLeft _ _ _ (qq54 + (qq484 + qq218)) _ qq483
   have qq491 := fun (qq486 : 0 < qq59) (qq487 : 0 ≤ qq58) => have qq490 := (fun (qq488 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq488 qq487) qq486 :);
     (HeckeWeil.Money.refuteLe _ _ qq490 :)
   let qq495 := qq206 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1) + qq34 + qq147)
   have qq496 := HeckeWeil.Money.payRight _ _ _ qq495 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq54 qq60 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq65 qq218 qq484 qq60
     (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq61 qq198 qq64 qq60 qq169)))
   let qq497 := qq484 + qq65
   have qq498 := HeckeWeil.Money.payLeft _ _ _ qq497 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq47 _ qq53 qq45 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq46 _ _ qq45
     (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq45)))
   have qq500 := HeckeWeil.Money.payRight _ _ _ qq206 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 qq35 _ qq147 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ _ qq34 _
     (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _)))
   let qq501 := qq283 + qq497
   have qq502 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq503 := HeckeWeil.Money.payLeft _ _ _ qq65 _ (HeckeWeil.Money.payRight _ _ _ qq150 _ qq502)
   have qq504 := HeckeWeil.Money.payRight _ _ _ qq258 _ (HeckeWeil.Money.payRight _ _ _ qq283 _ qq503)
   have qq505 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1 _ _ _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ qq258 qq501 _
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 qq206 qq224 qq257 _
     (HeckeWeil.Money.payRight _ _ _ qq205 _ qq222)))) qq504
   have qq514 := fun (qq509 : qq420 < qq38) (qq510 : 0 < qq37) => have qq513 := (fun (qq511 : qq37 ≤ qq328) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq37 qq38 (HeckeWeil.Money.Bridge.right qq37) _ qq328 qq420
     (@HeckeWeil.Money.Bridge.dyadic _ qq310 qq410 (@HeckeWeil.Money.Bridge.right qq310) 1) qq510 qq511) qq509 :); (HeckeWeil.Money.refuteLe _ _ qq513 :)
   have qq519 := fun (qq515 : 0 < qq398) => have qq518 := (fun (qq516 : qq394 ≤ 0) => have qq517 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 999999 0 qq394) qq516 :); (HeckeWeil.Money.absurdLe _ _ qq517 qq515 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq518 :)
   have qq525 := fun (qq520 : 0 < qq309) (qq521 : 0 ≤ qq308) => have qq524 := (fun (qq522 : qq29 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq522 qq521) qq520 :); (HeckeWeil.Money.refuteLe _ _ qq524 :)
   have qq538 := fun (qq533 : 0 ≤ qq308) (qq534 : 0 < qq307) => have qq537 := (fun (qq535 : qq41 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq535 qq534) qq533 :); (HeckeWeil.Money.refuteLt _ _ qq537 :)
   have qq552 := fun (qq387 : qq263 = qq59 → 0 < qq41 → qq41 ≤ qq263 → 0 < qq59) (qq388 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq294 ≤ qq41 → Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → qq60 ≤ qq45 → Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → qq60 = Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq62 → qq395 = qq396 + qq397 → qq399 = Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0) + qq395 → qq402 = qq403 + qq45 → qq404 = qq405 + qq406 → qq408 ≤ qq399 → HeckeWeil.Money.scale 1000 qq403 = HeckeWeil.Money.scale 1 qq409 → qq406 ≤ qq402 → qq409 = Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) + qq45 → qq410 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq411 → qq412 = qq45 + qq413 → qq411 = qq414 + qq412 → qq38 = qq415 → qq413 = qq416 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq62 → HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0) → Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
     (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0) → HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq397 = qq417 → qq405 = -qq45 → qq396 = -qq418 → qq418 = HeckeWeil.Money.scale 6 qq33 → qq408 = qq419 → qq36 = -qq33 → qq33 = HeckeWeil.Money.scale 100 qq41 → qq420 < qq38)
     (qq421 : qq312 = qq312 → qq37 < qq312 → qq5 ≤ qq55 → qq328 < qq37 → qq37 ≤ qq318) (qq422 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq423 : qq59 ≤ qq41) (qq424 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (qq425 : qq56 = qq52 + qq44) (qq426 : qq38 = qq415) (qq427 : qq413 = qq416) (qq428 : 0 < qq37) (qq429 : 0 < qq307) (qq430 : qq41 ≤ qq263)
     (qq431 : 0 ≤ qq307) (qq432 : qq263 = qq59) (qq433 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq62)
     (qq434 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq435 : Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq436 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq437 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1)
     (qq438 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq439 : Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq440 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) (qq441 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq442 : Real.log 1 = 0)
     (qq443 : 0 ≤ qq58) (qq444 : qq41 ≤ qq391) (qq445 : qq391 ≤ qq401) (qq446 : qq407 ≤ qq398) (qq447 : qq5 ≤ qq55) (qq448 : qq37 < qq312) (qq449 : 0 ≤ qq29) (qq450 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq451 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq452 : qq397 = qq417) (qq453 : qq405 = -qq45) (qq454 : qq396 = -qq418) (qq455 : qq418 = HeckeWeil.Money.scale 6 qq33) (qq456 : qq408 = qq419) (qq457 : qq52 = -qq49) (qq458 : qq49 = HeckeWeil.Money.scale 2 qq33)
     (qq459 : qq312 = qq312) (qq460 : qq36 = -qq33) (qq461 : qq33 = HeckeWeil.Money.scale 100 qq41) => have qq463 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq33 qq74 qq77
     (@HeckeWeil.Money.flipEq qq33 _ qq461)) (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq36 (HeckeWeil.Money.payNeg _ _ _ _ qq81) qq83 (@HeckeWeil.Money.flipEq qq36 _ qq460))) (@HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 1733 _ _ _ _ qq49 qq91 (HeckeWeil.Money.payRight _ _ _ qq90 _ qq92) (@HeckeWeil.Money.flipEq qq49 _ qq458)) (@HeckeWeil.Money.payLe 1733 _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq96) qq99
     (@HeckeWeil.Money.weakenEq qq52 _ qq457))) :); have qq464 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ qq111 _ _ _ qq112 qq116
     (@HeckeWeil.Money.flipEq _ _ qq451)) (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ qq111 _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq115) qq119 (@HeckeWeil.Money.flipEq _ _ qq450)))
     (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _) qq124 (@HeckeWeil.Money.flipEq _ _ qq442))
     (@HeckeWeil.Money.payLe 1733 _ _ _ qq415 qq38 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq130 qq132) (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq134) (@HeckeWeil.Money.flipEq qq38 qq415 qq426))) :);
     have qq506 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq501 _ qq500) qq505 qq422 :); have qq551 := (fun (qq462 : 0 < qq309) => have qq477 := (HeckeWeil.Money.protectCut _ qq470
     (HeckeWeil.Money.protectCut _ qq476 qq462 qq449) qq431 :); have qq478 := (HeckeWeil.Money.DB.mulLogP _ _ (qq387 qq432 qq477 qq430) :); have qq479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq163 qq167)
     (HeckeWeil.Money.payRight _ _ _ qq149 _ qq171) (HeckeWeil.Money.flipEq _ _ qq478) :); have qq480 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1733 _ _ _ qq56 _ (HeckeWeil.Money.payRight _ _ _ qq149 _ qq146) qq156
     (@HeckeWeil.Money.weakenEq qq56 _ qq425)) qq479 :); have qq481 := (HeckeWeil.Money.stepLT _ _ _ qq480 (@HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286399 _ qq200 _ _ _ qq201 qq208 qq441)
     (@HeckeWeil.Money.payLe 58970934187398635718202819467925431045324800 _ _ _ _ qq62 qq213 (HeckeWeil.Money.payRight _ _ _ qq207 _ qq214) qq433)) :); have qq492 := (HeckeWeil.Money.protectCut _ qq491 (qq387 qq432 qq477 qq430) qq443 :);
     have qq493 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq172 _ _ _ (HeckeWeil.Money.Bridge.right 1) qq492 qq424 :); have qq494 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq207 _ qq482) qq485 qq493 :);
     have qq499 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq496 (HeckeWeil.Money.payRight _ _ _ qq495 _ qq498) (@HeckeWeil.Money.Bridge.cmpLe _ qq59 qq60 (HeckeWeil.Money.Bridge.right qq59) _ qq41 qq45 (HeckeWeil.Money.Bridge.right qq41)
     (qq387 qq432 qq477 qq430) qq423) :); have qq507 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq41) 128 qq477 :); have qq508 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq295
     (@HeckeWeil.Money.payLeft 173300 _ _ qq293 qq41 (@HeckeWeil.Money.payLeft 173300 _ qq301 qq257 qq41 (@HeckeWeil.Money.payLeft 173300 qq70 qq72 _ qq41 qq42))) qq507 :); have qq526 := (HeckeWeil.Money.relax _ _
     (HeckeWeil.Money.protectCut _ qq476 qq462 qq449) :); have qq527 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ qq525 qq462 qq526) :); have qq528 := (HeckeWeil.Money.protectCut _ qq519
     (HeckeWeil.Money.stepTL _ _ _ qq527 qq446) :); have qq529 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ qq527 qq446) :); have qq530 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepTL _ _ _ qq477 qq444) qq445 :); have qq531 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq41) qq477 :); have qq532 := (HeckeWeil.Money.DB.mulPP _ _ qq531
     (HeckeWeil.Money.stepTL _ _ _ qq477 qq444) :); have qq539 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 qq41) (HeckeWeil.Money.protectCut _ qq538 qq526 qq429) :); have qq540 := (HeckeWeil.Money.DB.logPosLe _ _
     (HeckeWeil.Money.stepTL _ _ _ qq477 qq444) qq445 :); have qq541 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq41) qq477 :); have qq542 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.scaleSame 99 0 qq309) qq462 :); have qq543 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq476 qq462 qq449) :); have qq544 := (qq388 qq507 qq422 (@HeckeWeil.Money.Bridge.cmpLe _ qq59 qq60
     (HeckeWeil.Money.Bridge.right qq59) _ qq41 qq45 (HeckeWeil.Money.Bridge.right qq41) (qq387 qq432 qq477 qq430) qq423) qq493 qq478 (HeckeWeil.Money.DB.mulLogP _ _ qq528) qq529 (HeckeWeil.Money.DB.mulLogP _ _ qq530)
     (HeckeWeil.Money.DB.mulLogP _ _ qq532) (HeckeWeil.Money.DB.logPosLe _ _ qq527 qq446) (HeckeWeil.Money.DB.rpQ _ 0 999 qq539) qq540 (HeckeWeil.Money.DB.mulLogP _ _ qq541) (HeckeWeil.Money.DB.mulLogP _ _ qq542) qq543
     (HeckeWeil.Money.DB.mulLogP _ _ qq462) qq426 qq427 qq433 qq434 qq435 qq436 qq437 qq438 qq439 qq440 qq441 qq442 qq450 qq451 qq452 qq453 qq454 qq455 qq456 qq460 qq461 :); have qq545 := (qq421 qq459 qq448 qq447
     (HeckeWeil.Money.protectCut _ qq514 qq544 qq428) :); have qq546 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq37) _ qq318 _ (@HeckeWeil.Money.Bridge.dyadic _ qq55 qq56
     (@HeckeWeil.Money.Bridge.right qq55) 1) qq428 qq545 :); have qq547 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ qq293 qq38 (@HeckeWeil.Money.payRight 1733 qq40 qq257 qq301 qq38
     (@HeckeWeil.Money.payRight 1733 _ qq147 qq35 qq38 qq133))) qq305 qq546 :); have qq548 := (HeckeWeil.Money.stepTL _ _ _ qq506 (HeckeWeil.Money.stepLL _ _ _ qq508 qq547) :); have qq549 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepTL _ _ _ qq494 qq499) qq548 :); have qq550 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq463 qq464) (HeckeWeil.Money.stepTT _ _ _ qq481 qq549) :); (HeckeWeil.Money.crash _ qq550 :) :);
     (HeckeWeil.Money.refuteLt _ _ qq551 :)
   have qq557 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq59) _ (HeckeWeil.Money.payLeaf 0 1 qq263)
   have qq558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq557
   have qq559 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq263) _ (HeckeWeil.Money.payLeaf 1 1 qq59)
   have qq560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ qq559
   have qq566 := fun (qq553 : qq263 = qq59) (qq554 : 0 < qq41) (qq555 : qq41 ≤ qq263) => have qq561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq558 qq560 (HeckeWeil.Money.weakenEq _ _ qq553) :); have qq562 := (HeckeWeil.Money.stepLT _ _ _ qq561
     (@HeckeWeil.Money.payLt 0 _ _ _ _ qq41 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq554) :); have qq565 := (fun (qq556 : qq59 ≤ 0) =>
     have qq563 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq59 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq59 qq559) (@HeckeWeil.Money.payZero 1 _) qq556) (@HeckeWeil.Money.payLe 1 _ _ _ qq41 qq263
     (@HeckeWeil.Money.payLeft 1 _ _ _ qq41 (@HeckeWeil.Money.payLeaf 1 1 qq41)) qq558 qq555) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq562 qq563) :) :); (HeckeWeil.Money.refuteLe _ _ qq565 :)
   let qq605 := HeckeWeil.Money.scale 10647552000 qq33
   let qq606 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq605
   let qq607 := HeckeWeil.Money.scale 3549184000 qq36
   let qq608 := HeckeWeil.Money.scale 3549184000 qq38 + HeckeWeil.Money.scale 3549184000 qq44
   let qq609 := qq606 + (qq607 + qq608)
   have qq610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1) _
     (HeckeWeil.Money.payLeaf 0 354918400000 qq41)
   have qq611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq610
   let qq612 := HeckeWeil.Money.scale 3549184000 qq413
   let qq613 := HeckeWeil.Money.scale 120772473215792405950879374270311282780832288768000 qq45 + qq612
   let qq614 := HeckeWeil.Money.scale 3549184000 qq412
   let qq615 := HeckeWeil.Money.scale 3549184000 qq411
   let qq616 := HeckeWeil.Money.scale 3549184000 qq414
   let qq617 := qq614 + (qq615 + qq616)
   let qq618 := qq613 + qq617
   let qq619 := HeckeWeil.Money.scale 3549184000 qq410
   let qq620 := qq619 + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq621 := HeckeWeil.Money.scale 1774592000 qq418
   let qq622 := qq621 + HeckeWeil.Money.scale 1774592000 qq396
   let qq623 := HeckeWeil.Money.scale 1774592000 qq408 + qq622
   let qq624 := qq620 + qq623
   let qq625 := qq618 + qq624
   have qq626 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payLeft _ _ _ qq609 _ qq611)
   let qq627 := HeckeWeil.Money.scale 7098368000 qq405
   let qq628 := HeckeWeil.Money.scale 7098368000 qq404
   let qq629 := qq628 + HeckeWeil.Money.scale 1774592000 qq397
   let qq630 := qq627 + HeckeWeil.Money.scale 7098368000 qq406 + qq629
   let qq631 := HeckeWeil.Money.scale 1774592000 qq395
   let qq632 := qq631 + HeckeWeil.Money.scale 1774592000 qq399
   let qq633 := HeckeWeil.Money.scale 7098368 qq409
   let qq634 := HeckeWeil.Money.scale 7098368000 qq403
   let qq635 := qq633 + qq634
   let qq636 := HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + qq635
   let qq637 := qq632 + qq636
   let qq638 := qq630 + qq637
   let qq639 := HeckeWeil.Money.scale 7098368000 qq402
   let qq640 := qq639 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq641 := HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 qq60
   let qq642 := HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 qq62
   let qq643 := qq642 + HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq644 := qq641 + qq643
   let qq645 := qq640 + qq644
   let qq646 := qq645 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let qq647 := qq638 + qq646
   let qq648 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1 + qq69
   let qq649 := qq648 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq650 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1 + HeckeWeil.Money.scale 354918400000 qq41
   let qq651 := qq650 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq609 + qq625 + qq647
   have qq652 := HeckeWeil.Money.payScale 3549184000 100 (qq649 + qq609 + qq625 + qq647) qq651 qq41 (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq626)
   have qq653 := HeckeWeil.Money.payLeaf 10647552000 3549184000 qq33
   have qq654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq653
   have qq655 := HeckeWeil.Money.payLeft _ _ _ (qq607 + qq608) _ qq654
   have qq656 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq655)
   have qq658 := HeckeWeil.Money.payLeaf 14196736000 3549184000 qq33
   have qq659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq658
   have qq660 := HeckeWeil.Money.payLeft _ _ _ (qq607 + qq608) _ qq659
   have qq661 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq660)
   have qq662 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq661)
   have qq663 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1) + HeckeWeil.Money.scale 17745920000 qq33) _ (@HeckeWeil.Money.payLeft 3549184000 qq607 _ qq608 qq36 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 qq36))
   have qq664 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq663)
   have qq666 := HeckeWeil.Money.payRight _ _ _ qq613 _ (@HeckeWeil.Money.payRight 3549184000 _ _ qq614 qq414 (@HeckeWeil.Money.payRight 3549184000 _ qq616 qq615 qq414 (@HeckeWeil.Money.payLeaf 0 3549184000 qq414)))
   let qq667 := HeckeWeil.Money.scale 7098368000 qq36 + qq608
   let qq668 := qq649 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1) + HeckeWeil.Money.scale 17745920000 qq33 + qq667)
   have qq669 := HeckeWeil.Money.payRight _ _ _ qq668 _ (HeckeWeil.Money.payLeft _ _ _ qq624 _ qq666)
   let qq670 := qq614 + (qq615 + HeckeWeil.Money.scale 0 qq414)
   let qq671 := qq613 + qq670
   have qq672 := HeckeWeil.Money.payScale 1774592000 2 (qq668 + (qq671 + qq624) + qq647) (qq668 + qq625 + qq647) qq414 (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq669)
   have qq673 := HeckeWeil.Money.payRight _ _ _ qq671 _ (@HeckeWeil.Money.payRight 1774592000 qq623 _ qq620 qq408 (@HeckeWeil.Money.payLeft 1774592000 _ _ qq622 qq408 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq408)))
   have qq674 := HeckeWeil.Money.payLeft _ _ _ qq647 _ (HeckeWeil.Money.payRight _ _ _ qq668 _ qq673)
   have qq676 := HeckeWeil.Money.payLeaf 7098368000 10647552000 qq33
   have qq677 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638
     (Real.log 1)) _ qq676
   have qq678 := HeckeWeil.Money.payRight _ _ _ qq649 _ (HeckeWeil.Money.payLeft _ _ _ qq667 _ qq677)
   let qq679 := HeckeWeil.Money.scale 3549184000 qq408
   let qq680 := qq679 + qq622
   let qq681 := qq671 + (qq620 + qq680)
   have qq682 := HeckeWeil.Money.payLeft _ _ _ qq647 _ (HeckeWeil.Money.payLeft _ _ _ qq681 _ qq678)
   let qq683 := HeckeWeil.Money.scale 7098368000 qq33
   let qq684 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log 1) + qq683 + qq667
   let qq685 := qq649 + qq684
   have qq686 := HeckeWeil.Money.payScale 1774592000 6 (qq685 + qq681 + qq647) (qq668 + qq681 + qq647) qq33 qq682
   have qq687 := HeckeWeil.Money.payRight _ _ _ qq620 _ (@HeckeWeil.Money.payRight 1774592000 qq622 _ qq679 qq418 (@HeckeWeil.Money.payLeft 1774592000 qq621 _ _ qq418 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq418)))
   have qq688 := HeckeWeil.Money.payRight _ _ _ qq685 _ (HeckeWeil.Money.payRight _ _ _ qq671 _ qq687)
   have qq691 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 qq418) _ (HeckeWeil.Money.payLeaf 0 1774592000 qq396)
   have qq692 := HeckeWeil.Money.payRight _ _ _ qq620 _ (HeckeWeil.Money.payRight _ _ _ qq679 _ qq691)
   have qq693 := HeckeWeil.Money.payRight _ _ _ qq685 _ (HeckeWeil.Money.payRight _ _ _ qq671 _ qq692)
   have qq694 := HeckeWeil.Money.payLeaf 1774592000 1774592000 qq418
   have qq695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq396) _ qq694
   have qq696 := HeckeWeil.Money.payRight _ _ _ qq620 _ (HeckeWeil.Money.payRight _ _ _ qq679 _ qq695)
   have qq697 := HeckeWeil.Money.payRight _ _ _ qq685 _ (HeckeWeil.Money.payRight _ _ _ qq671 _ qq696)
   have qq698 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq697)
   have qq700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368000 qq406) _ (HeckeWeil.Money.payLeaf 0 7098368000 qq405)
   have qq701 := HeckeWeil.Money.payLeft _ _ _ qq637 _ (HeckeWeil.Money.payLeft _ _ _ qq629 _ qq700)
   let qq702 := qq679 + (qq621 + HeckeWeil.Money.scale 0 qq396)
   let qq703 := qq620 + qq702
   have qq704 := HeckeWeil.Money.payRight _ _ _ (qq685 + (qq671 + qq703)) _ (HeckeWeil.Money.payLeft _ _ _ qq646 _ qq701)
   have qq705 := HeckeWeil.Money.payLeft _ _ _ qq703 _ (@HeckeWeil.Money.payLeft 7098368000 _ qq613 qq670 qq45 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq612 qq45
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 7098368000 qq45)))
   let qq706 := HeckeWeil.Money.scale 0 qq405 + HeckeWeil.Money.scale 7098368000 qq406
   have qq707 := HeckeWeil.Money.payLeft _ _ _ (qq706 + qq629 + qq637 + qq646) _ (HeckeWeil.Money.payRight _ _ _ qq685 _ qq705)
   have qq709 := HeckeWeil.Money.payLeft _ _ _ qq637 _ (@HeckeWeil.Money.payRight 1774592000 _ qq629 qq706 qq397 (@HeckeWeil.Money.payRight 1774592000 _ _ qq628 qq397 (@HeckeWeil.Money.payLeaf 0 1774592000 qq397)))
   let qq710 := HeckeWeil.Money.scale 120772473215792405950879374270311282780825190400000 qq45
   let qq711 := qq710 + qq612 + qq670
   let qq712 := qq711 + qq703
   let qq713 := qq685 + qq712
   have qq714 := HeckeWeil.Money.payRight _ _ _ qq713 _ (HeckeWeil.Money.payLeft _ _ _ qq646 _ qq709)
   have qq715 := HeckeWeil.Money.payLeaf 7098368000 7098368000 qq404
   let qq716 := HeckeWeil.Money.scale 0 qq397
   have qq717 := HeckeWeil.Money.payRight _ _ _ qq706 _ (HeckeWeil.Money.payLeft _ _ _ qq716 _ qq715)
   have qq718 := HeckeWeil.Money.payLeft _ _ _ qq646 _ (HeckeWeil.Money.payLeft _ _ _ qq637 _ qq717)
   let qq719 := qq628 + qq716
   let qq720 := qq706 + (HeckeWeil.Money.scale 14196736000 qq404 + qq716)
   let qq721 := qq720 + qq637
   let qq722 := qq721 + qq646
   let qq723 := qq713 + qq722
   have qq724 := HeckeWeil.Money.payScale 1774592000 4 (qq713 + (qq706 + qq719 + qq637 + qq646)) qq723 qq404 (HeckeWeil.Money.payRight _ _ _ qq713 _ qq718)
   have qq726 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq727 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq726)
   have qq728 := HeckeWeil.Money.payLeft _ _ _ qq712 _ (HeckeWeil.Money.payLeft _ _ _ qq684 _ qq727)
   let qq729 := HeckeWeil.Money.scale 120772473215792405950879374270311282780825190400000 1 + qq69
   let qq730 := qq729 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq731 := qq730 + qq684 + qq712
   let qq732 := qq731 + qq722
   have qq733 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780821634117632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq732 qq723 1
     (HeckeWeil.Money.payLeft _ _ _ qq722 _ qq728)
   have qq734 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq735 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq734
   have qq736 := HeckeWeil.Money.payLeft _ _ _ qq684 _ (HeckeWeil.Money.payRight _ _ _ qq729 _ qq735)
   have qq737 := HeckeWeil.Money.payLeft _ _ _ qq722 _ (HeckeWeil.Money.payLeft _ _ _ qq712 _ qq736)
   have qq738 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780821634117632 1 qq732 (qq729 + (HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq684 + qq712 + qq722) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq737
   have qq740 := HeckeWeil.Money.payRight _ _ _ qq640 _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 qq643 _ qq641 _
     (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ _ qq642 _ (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 _)))
   have qq741 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq740
   have qq742 := HeckeWeil.Money.payRight _ _ _ qq731 _ (HeckeWeil.Money.payRight _ _ _ qq721 _ qq741)
   have qq746 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 120772473215792405950879374270311282780814528651264
     (Real.log 1)
   have qq747 := HeckeWeil.Money.payLeft _ _ _ qq667 _ (HeckeWeil.Money.payLeft _ _ _ qq683 _ qq746)
   have qq748 := HeckeWeil.Money.payLeft _ _ _ qq712 _ (HeckeWeil.Money.payRight _ _ _ qq730 _ qq747)
   let qq749 := qq641 + (qq642 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq750 := qq640 + qq749
   let qq751 := qq750 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have qq752 := HeckeWeil.Money.payLeft _ _ _ (qq721 + qq751) _ qq748
   have qq754 := HeckeWeil.Money.payRight _ _ _ qq720 _ (@HeckeWeil.Money.payRight 1774592000 _ qq636 qq632 _ (@HeckeWeil.Money.payLeft 1774592000 _ _ qq635 _ (@HeckeWeil.Money.payLeaf 0 1774592000 _)))
   let qq755 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902 (Real.log 1) + qq683 + qq667
   let qq756 := qq730 + qq755 + qq712
   have qq757 := HeckeWeil.Money.payRight _ _ _ qq756 _ (HeckeWeil.Money.payLeft _ _ _ qq751 _ qq754)
   have qq758 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
   have qq759 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq758
   have qq760 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq759
   let qq761 := qq632 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + qq635)
   let qq762 := qq720 + qq761
   have qq763 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq760)
   let qq764 := qq762 + qq751
   let qq765 := qq762 + (qq750 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   let qq766 := qq756 + qq765
   have qq767 := HeckeWeil.Money.payScale 1774592000 1 (qq756 + qq764) qq766 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (HeckeWeil.Money.payRight _ _ _ qq756 _ qq763)
   have qq768 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
   have qq769 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq768
   have qq770 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq769
   have qq771 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq770)
   have qq772 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq767 (HeckeWeil.Money.payRight _ _ _ qq756 _ qq771)
   have qq774 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 10647552000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq775 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq774
   have qq776 := HeckeWeil.Money.payLeft _ _ _ qq755 _ (HeckeWeil.Money.payRight _ _ _ qq729 _ qq775)
   have qq777 := HeckeWeil.Money.payLeft _ _ _ qq765 _ (HeckeWeil.Money.payLeft _ _ _ qq712 _ qq776)
   let qq778 := qq729 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq779 := HeckeWeil.Money.payScale 1774592000 6 qq766 (qq778 + qq755 + qq712 + qq765) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq777
   have qq780 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100599608777902 1774592000 (Real.log 1)
   have qq781 := HeckeWeil.Money.payLeft _ _ _ qq667 _ (HeckeWeil.Money.payLeft _ _ _ qq683 _ qq780)
   have qq782 := HeckeWeil.Money.payLeft _ _ _ qq712 _ (HeckeWeil.Money.payRight _ _ _ qq778 _ qq781)
   have qq783 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq779 (HeckeWeil.Money.payLeft _ _ _ qq765 _ qq782)
   have qq785 := HeckeWeil.Money.payLeaf 1774592000 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
   have qq786 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ qq785
   have qq787 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq786
   have qq788 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq787)
   let qq789 := qq778 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100601383369902 (Real.log 1) + qq683 + qq667) + qq712
   have qq790 := HeckeWeil.Money.payScale 1774592000 1 (qq789 + qq764) (qq789 + (qq762 + (qq750 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 3549184000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 8880058368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) (HeckeWeil.Money.payRight _ _ _ qq789 _ qq788)
   have qq791 := HeckeWeil.Money.payLeaf 8880058368 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq792 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq791
   have qq793 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq792
   have qq794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq793
   have qq795 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq794)
   have qq796 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq790 (HeckeWeil.Money.payRight _ _ _ qq789 _ qq795)
   have qq798 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 10654650368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq786
   have qq799 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq798)
   have qq800 := HeckeWeil.Money.payLeaf 10654650368 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq801 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq800
   have qq802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq801
   have qq803 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq802
   have qq804 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq803)
   let qq805 := qq762 + (qq750 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 14203834368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq806 := HeckeWeil.Money.payScale 1774592000 2 (qq789 + (qq762 + (qq750 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 10654650368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (qq789 + qq805) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq789 _ qq804)
   have qq807 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100601383369902 1774592000 (Real.log 1)
   have qq808 := HeckeWeil.Money.payLeft _ _ _ qq667 _ (HeckeWeil.Money.payLeft _ _ _ qq683 _ qq807)
   have qq809 := HeckeWeil.Money.payLeft _ _ _ qq712 _ (HeckeWeil.Money.payRight _ _ _ qq778 _ qq808)
   have qq810 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq806 (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq809)
   have qq814 := HeckeWeil.Money.payRight _ _ _ qq711 _ (@HeckeWeil.Money.payLeft 3556282368 _ qq620 qq702 _ (@HeckeWeil.Money.payRight 3556282368 _ _ qq619 _ (@HeckeWeil.Money.payLeaf 0 3556282368 _)))
   let qq815 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902 (Real.log 1) + qq683 + qq667
   let qq816 := qq778 + qq815
   have qq817 := HeckeWeil.Money.payLeft _ _ _ qq805 _ (HeckeWeil.Money.payRight _ _ _ qq816 _ qq814)
   have qq818 := HeckeWeil.Money.payLeaf 14203834368 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq819 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq818
   have qq820 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq819
   have qq821 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq820
   have qq822 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq821)
   let qq823 := qq619 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq702
   let qq824 := qq711 + qq823
   let qq825 := qq816 + qq824
   let qq826 := qq750 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let qq827 := qq762 + qq826
   let qq828 := qq825 + qq827
   have qq829 := HeckeWeil.Money.payScale 3556282368 1 (qq825 + qq805) qq828 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq825 _ qq822)
   have qq830 := HeckeWeil.Money.payLeaf 3556282368 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have qq831 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq830
   have qq832 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq831
   have qq833 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq832
   have qq834 := HeckeWeil.Money.payRight _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq750 _ qq833)
   have qq835 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq829 (HeckeWeil.Money.payRight _ _ _ qq825 _ qq834)
   have qq837 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265482647552000 7112564736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq838 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq837
   have qq839 := HeckeWeil.Money.payLeft _ _ _ qq815 _ (HeckeWeil.Money.payRight _ _ _ qq729 _ qq838)
   have qq840 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payLeft _ _ _ qq824 _ qq839)
   let qq841 := qq729 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265489760116736
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq842 := HeckeWeil.Money.payScale 3556282368 2 qq828 (qq841 + qq815 + qq824 + qq827) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq840
   have qq843 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100603157961902 3556282368 (Real.log 1)
   have qq844 := HeckeWeil.Money.payLeft _ _ _ qq667 _ (HeckeWeil.Money.payLeft _ _ _ qq683 _ qq843)
   have qq845 := HeckeWeil.Money.payLeft _ _ _ qq824 _ (HeckeWeil.Money.payRight _ _ _ qq841 _ qq844)
   have qq846 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq842 (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq845)
   have qq848 := HeckeWeil.Money.payLeft _ _ _ qq823 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ qq670 qq413 (@HeckeWeil.Money.payRight 3549184000 _ qq612 qq710 qq413 (@HeckeWeil.Money.payLeaf 0 3549184000 qq413)))
   have qq849 := HeckeWeil.Money.payRight _ _ _ (qq841 + (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270
     (Real.log 1) + qq683 + qq667)) _ qq848
   have qq850 := HeckeWeil.Money.payLeaf 7098368000 3549184000 qq33
   have qq851 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270
     (Real.log 1)) _ qq850
   have qq852 := HeckeWeil.Money.payRight _ _ _ qq841 _ (HeckeWeil.Money.payLeft _ _ _ qq667 _ qq851)
   let qq853 := qq710 + HeckeWeil.Money.scale 0 qq413
   let qq854 := qq853 + qq670 + qq823
   have qq855 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payLeft _ _ _ qq854 _ qq852)
   let qq856 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 (Real.log 1) + qq605
   have qq857 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq44
   have qq858 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 qq38) _ qq857
   have qq859 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368000 qq36) _ qq858
   have qq860 := HeckeWeil.Money.payRight _ _ _ qq841 _ (HeckeWeil.Money.payRight _ _ _ qq856 _ qq859)
   have qq861 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payLeft _ _ _ qq854 _ qq860)
   have qq863 := HeckeWeil.Money.payRight _ _ _ qq841 _ (@HeckeWeil.Money.payRight 3549184000 _ qq667 qq856 qq36 (@HeckeWeil.Money.payLeft 3549184000 qq607 _ qq608 qq36 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 qq36)))
   have qq864 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payLeft _ _ _ qq854 _ qq863)
   have qq865 := HeckeWeil.Money.payRight _ _ _ qq856 _ (@HeckeWeil.Money.payRight 3549184000 qq608 _ qq607 qq38 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ qq38 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 qq38)))
   have qq866 := HeckeWeil.Money.payLeft _ _ _ qq854 _ (HeckeWeil.Money.payRight _ _ _ qq841 _ qq865)
   have qq868 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq414) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq411)
   have qq869 := HeckeWeil.Money.payRight _ _ _ qq853 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq868)
   let qq870 := qq607 + (HeckeWeil.Money.scale 7098368000 qq38 + HeckeWeil.Money.scale 3549184000 qq44)
   let qq871 := qq856 + qq870
   let qq872 := qq841 + qq871
   have qq873 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payLeft _ _ _ qq823 _ qq869)
   have qq874 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq411) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq414)
   have qq875 := HeckeWeil.Money.payRight _ _ _ qq853 _ (HeckeWeil.Money.payRight _ _ _ qq614 _ qq874)
   have qq876 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payLeft _ _ _ qq823 _ qq875)
   have qq877 := HeckeWeil.Money.payLeaf 3549184000 3549184000 qq412
   have qq878 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq411 + qq616) _ qq877
   have qq879 := HeckeWeil.Money.payLeft _ _ _ qq823 _ (HeckeWeil.Money.payRight _ _ _ qq853 _ qq878)
   have qq880 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payRight _ _ _ qq872 _ qq879)
   have qq881 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq876) qq880
   have qq886 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 3549184000 qq45
   have qq887 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq413) _ qq886
   have qq888 := HeckeWeil.Money.payLeft _ _ _ (qq614 + (HeckeWeil.Money.scale 0 qq411 + qq616)) _ qq887
   have qq889 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payLeft _ _ _ qq823 _ qq888)
   have qq890 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780828739584000 qq45) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq413)
   have qq891 := HeckeWeil.Money.payLeft _ _ _ (qq614 + (HeckeWeil.Money.scale 0 qq411 + qq616)) _ qq890
   have qq892 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payLeft _ _ _ qq823 _ qq891)
   have qq893 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq889) (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq892)
   let qq895 := HeckeWeil.Money.scale 120772473215792405950879374270311282780828739584000 qq45 + qq612
   let qq896 := qq895 + (qq614 + (HeckeWeil.Money.scale 0 qq411 + qq616))
   have qq897 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq410)
   have qq898 := HeckeWeil.Money.payRight _ _ _ qq896 _ (HeckeWeil.Money.payLeft _ _ _ qq702 _ qq897)
   have qq899 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payRight _ _ _ qq872 _ qq898)
   have qq900 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq901 := HeckeWeil.Money.scale 0 qq410
   have qq902 := HeckeWeil.Money.payLeft _ _ _ qq702 _ (HeckeWeil.Money.payRight _ _ _ qq901 _ qq900)
   have qq903 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payRight _ _ _ qq896 _ qq902)
   let qq904 := qq901 + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq702
   have qq905 := HeckeWeil.Money.payLeft _ _ _ qq904 _ (@HeckeWeil.Money.payRight 3549184000 _ qq617 qq895 qq411 (@HeckeWeil.Money.payRight 3549184000 _ _ qq614 qq411 (@HeckeWeil.Money.payLeft 3549184000 _ qq615 qq616 qq411
     (HeckeWeil.Money.payLeaf 0 3549184000 qq411))))
   have qq906 := HeckeWeil.Money.payLeft _ _ _ qq827 _ (HeckeWeil.Money.payRight _ _ _ qq872 _ qq905)
   have qq907 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq903) qq906
   have qq909 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ (@HeckeWeil.Money.payLeft 7098368 _ qq633 qq634 qq409 (@HeckeWeil.Money.payLeaf 0 7098368 qq409))
   have qq910 := HeckeWeil.Money.payRight _ _ _ qq720 _ (HeckeWeil.Money.payRight _ _ _ qq632 _ qq909)
   let qq911 := qq895 + qq617
   have qq912 := HeckeWeil.Money.payRight _ _ _ (qq872 + (qq911 + qq904)) _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq910)
   have qq913 := HeckeWeil.Money.payLeaf 3549184000 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have qq914 := HeckeWeil.Money.payLeft _ _ _ qq702 _ (HeckeWeil.Money.payRight _ _ _ qq901 _ qq913)
   have qq915 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payRight _ _ _ qq911 _ qq914)
   let qq916 := HeckeWeil.Money.scale 0 qq409
   let qq917 := qq720 + (qq632 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (qq916 + qq634))) + qq826
   let qq918 := qq901 + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let qq919 := qq918 + qq702
   have qq920 := HeckeWeil.Money.payLeft _ _ _ qq919 _ (@HeckeWeil.Money.payLeft 7098368 qq895 _ qq617 qq45 (@HeckeWeil.Money.payLeft 7098368 _ _ qq612 qq45
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780828739584000 7098368 qq45)))
   have qq921 := HeckeWeil.Money.payLeft _ _ _ qq917 _ (HeckeWeil.Money.payRight _ _ _ qq872 _ qq920)
   have qq922 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq917 _ qq915) qq921
   have qq924 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ (@HeckeWeil.Money.payRight 7098368000 _ qq634 qq916 qq403 (@HeckeWeil.Money.payLeaf 0 7098368000 qq403))
   have qq925 := HeckeWeil.Money.payRight _ _ _ qq720 _ (HeckeWeil.Money.payRight _ _ _ qq632 _ qq924)
   let qq926 := qq872 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780828746682368 qq45 + qq612 + qq617 + qq919)
   have qq927 := HeckeWeil.Money.payRight _ _ _ qq926 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq925)
   let qq928 := HeckeWeil.Money.scale 0 qq403
   let qq929 := qq926 + (qq720 + (qq632 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (qq916 + qq928))) + qq826)
   have qq930 := HeckeWeil.Money.payScale 7098368 1000 qq929 (qq926 + qq917) qq403 qq927
   have qq931 := HeckeWeil.Money.payLeft _ _ _ qq928 _ (HeckeWeil.Money.payLeaf 0 7098368 qq409)
   have qq932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ qq931
   have qq933 := HeckeWeil.Money.payRight _ _ _ qq720 _ (HeckeWeil.Money.payRight _ _ _ qq632 _ qq932)
   have qq934 := HeckeWeil.Money.payRight _ _ _ qq926 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq933)
   let qq935 := qq632 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (qq633 + qq928))
   have qq936 := HeckeWeil.Money.payScale 7098368 1 qq929 (qq926 + (qq720 + qq935 + qq826)) qq409 qq934
   have qq939 := HeckeWeil.Money.payRight _ _ _ qq926 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq826 qq405 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq935 qq405 (@HeckeWeil.Money.payLeft 7098368000 qq706 _ qq719 qq405 qq700)))
   have qq940 := HeckeWeil.Money.payLeft _ _ _ qq935 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq719 qq406 (@HeckeWeil.Money.payRight 7098368000 _ _ qq627 qq406 (@HeckeWeil.Money.payLeaf 7098368000 7098368000 qq406)))
   have qq941 := HeckeWeil.Money.payRight _ _ _ qq926 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq940)
   have qq943 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 7098368000 _ qq640 qq749 qq402 (@HeckeWeil.Money.payLeft 7098368000 _ qq639 _ qq402
     (@HeckeWeil.Money.payLeaf 0 7098368000 qq402)))
   let qq944 := qq627 + HeckeWeil.Money.scale 14196736000 qq406
   let qq945 := qq944 + qq719
   have qq946 := HeckeWeil.Money.payRight _ _ _ (qq945 + qq935) _ qq943
   have qq947 := HeckeWeil.Money.payRight _ _ _ qq633 _ (HeckeWeil.Money.payLeaf 0 7098368000 qq403)
   have qq948 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ qq947
   have qq949 := HeckeWeil.Money.payRight _ _ _ qq945 _ (HeckeWeil.Money.payRight _ _ _ qq632 _ qq948)
   let qq950 := HeckeWeil.Money.scale 0 qq402
   let qq951 := qq950 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq952 := qq951 + qq749 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have qq953 := HeckeWeil.Money.payRight _ _ _ qq926 _ (HeckeWeil.Money.payLeft _ _ _ qq952 _ qq949)
   have qq954 := HeckeWeil.Money.payLeft _ _ _ qq919 _ (@HeckeWeil.Money.payLeft 7098368000 _ _ qq617 qq45 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq612 qq45
     (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780828746682368 7098368000 qq45)))
   have qq955 := HeckeWeil.Money.payLeft _ _ _ (qq945 + qq761 + qq952) _ (HeckeWeil.Money.payRight _ _ _ qq872 _ qq954)
   have qq957 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + qq635) _ (@HeckeWeil.Money.payRight 1774592000 _ _ qq631 qq399 (@HeckeWeil.Money.payLeaf 0 1774592000 qq399))
   have qq958 := HeckeWeil.Money.payLeft _ _ _ qq952 _ (HeckeWeil.Money.payRight _ _ _ qq945 _ qq957)
   let qq959 := HeckeWeil.Money.scale 120772473215792405950879374270311282780835845050368 qq45 + qq612 + qq617
   let qq960 := qq872 + (qq959 + qq919)
   have qq961 := HeckeWeil.Money.payLeaf 0 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
   have qq962 := HeckeWeil.Money.payRight _ _ _ (qq631 + HeckeWeil.Money.scale 0 qq399) _ (HeckeWeil.Money.payLeft _ _ _ qq635 _ qq961)
   have qq963 := HeckeWeil.Money.payLeft _ _ _ qq952 _ (HeckeWeil.Money.payRight _ _ _ qq945 _ qq962)
   have qq964 := HeckeWeil.Money.payLeaf 1774592000 1774592000 qq395
   have qq965 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq399) _ qq964
   have qq966 := HeckeWeil.Money.payRight _ _ _ qq945 _ (HeckeWeil.Money.payLeft _ _ _ qq636 _ qq965)
   have qq967 := HeckeWeil.Money.payRight _ _ _ qq960 _ (HeckeWeil.Money.payLeft _ _ _ qq952 _ qq966)
   have qq968 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq960 _ qq963) qq967
   have qq970 := HeckeWeil.Money.payRight _ _ _ qq918 _ (@HeckeWeil.Money.payRight 1774592000 _ qq622 qq679 qq396 (@HeckeWeil.Money.payRight 1774592000 _ _ qq621 qq396 (HeckeWeil.Money.payLeaf 0 1774592000 qq396)))
   have qq971 := HeckeWeil.Money.payRight _ _ _ qq872 _ (HeckeWeil.Money.payRight _ _ _ qq959 _ qq970)
   let qq972 := qq631 + HeckeWeil.Money.scale 0 qq399 + qq636
   have qq973 := HeckeWeil.Money.payLeft _ _ _ (qq945 + qq972 + qq952) _ qq971
   have qq974 := HeckeWeil.Money.payRight _ _ _ qq944 _ (@HeckeWeil.Money.payRight 1774592000 qq716 _ qq628 qq397 (@HeckeWeil.Money.payLeaf 0 1774592000 qq397))
   have qq975 := HeckeWeil.Money.payLeft _ _ _ qq952 _ (HeckeWeil.Money.payLeft _ _ _ qq972 _ qq974)
   let qq976 := qq959 + (qq918 + qq680)
   let qq977 := qq872 + qq976
   have qq978 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq973 (HeckeWeil.Money.payRight _ _ _ qq977 _ qq975)
   have qq980 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 120772473215792405950879374270311282780821634117632
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq981 := HeckeWeil.Money.payLeft _ _ _ (qq641 + (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq950 _ qq980)
   have qq982 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq981
   let qq983 := qq944 + qq629 + qq972
   have qq984 := HeckeWeil.Money.payRight _ _ _ qq977 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq982)
   have qq985 := HeckeWeil.Money.payLeaf 0 120772473215792405950879374270311282780821634117632 qq62
   have qq986 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq985
   have qq987 := HeckeWeil.Money.payRight _ _ _ qq951 _ (HeckeWeil.Money.payRight _ _ _ qq641 _ qq986)
   have qq988 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq987
   have qq989 := HeckeWeil.Money.payRight _ _ _ qq977 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq988)
   let qq990 := qq950 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq991 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 qq60
   have qq992 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq991
   have qq993 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq990 _ qq992)
   have qq994 := HeckeWeil.Money.payRight _ _ _ qq977 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq993)
   have qq998 := HeckeWeil.Money.payLeaf 17760116736 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265472000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq999 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq998
   have qq1000 := HeckeWeil.Money.payLeft _ _ _ qq871 _ (HeckeWeil.Money.payRight _ _ _ qq729 _ qq999)
   let qq1001 := HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 qq60
   let qq1002 := qq983 + (qq990 + (qq1001 + (HeckeWeil.Money.scale 0 qq62 + HeckeWeil.Money.scale 241544946431584811901758748540622565561643268235264 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1003 := HeckeWeil.Money.payLeft _ _ _ qq1002 _ (HeckeWeil.Money.payLeft _ _ _ qq976 _ qq1000)
   let qq1004 := qq729 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq871 + qq976 + qq1002
   have qq1005 := HeckeWeil.Money.payScale 174224571863520493293247799005065324265466869760000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 10000 qq1004 (qq977 + qq1002) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq1003
   have qq1006 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780825190400000 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 1
   have qq1007 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq1006)
   have qq1008 := HeckeWeil.Money.payLeft _ _ _ qq976 _ (HeckeWeil.Money.payLeft _ _ _ qq871 _ qq1007)
   let qq1009 := HeckeWeil.Money.scale 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + qq69
   let qq1010 := qq1009 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq1011 := qq1010 + qq871
   let qq1012 := qq1011 + qq976
   have qq1013 := HeckeWeil.Money.payScale 174224571863520493293247799005065324265466869760000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 6932 qq1004 (qq1012 + qq1002) 1
     (HeckeWeil.Money.payLeft _ _ _ qq1002 _ qq1008)
   have qq1015 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780821634117632 120772473215792405950879374270311282780821634117632 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq1016 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq62) _ qq1015
   have qq1017 := HeckeWeil.Money.payRight _ _ _ qq990 _ (HeckeWeil.Money.payRight _ _ _ qq1001 _ qq1016)
   have qq1018 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1017
   have qq1019 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq1018)
   have qq1020 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ _ qq990 qq62
     (@HeckeWeil.Money.payRight 120772473215792405950879374270311282780821634117632 _ qq643 qq1001 qq62 (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ qq642 _ qq62 qq985)))
   have qq1021 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq1020)
   have qq1023 := HeckeWeil.Money.payLeft _ _ _ qq972 _ (@HeckeWeil.Money.payLeft 7098368000 _ qq944 qq629 qq406 (@HeckeWeil.Money.payRight 7098368000 _ _ qq627 qq406 (@HeckeWeil.Money.payLeaf 7098368000 7098368000 qq406)))
   let qq1024 := qq1001 + qq643
   have qq1025 := HeckeWeil.Money.payLeft _ _ _ (qq990 + qq1024 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq1023
   have qq1026 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 7098368000 qq990 _ qq1024 qq402
     (@HeckeWeil.Money.payLeft 7098368000 qq950 qq639 _ qq402 (@HeckeWeil.Money.payLeaf 0 7098368000 qq402)))
   let qq1027 := qq630 + qq972
   have qq1028 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (HeckeWeil.Money.payRight _ _ _ qq1027 _ qq1026)
   have qq1030 := HeckeWeil.Money.payRight _ _ _ qq918 _ (@HeckeWeil.Money.payLeft 1774592000 _ qq679 qq622 qq408 (@HeckeWeil.Money.payLeaf 1774592000 1774592000 qq408))
   have qq1031 := HeckeWeil.Money.payRight _ _ _ qq1011 _ (HeckeWeil.Money.payRight _ _ _ qq959 _ qq1030)
   let qq1032 := qq639 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1024 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have qq1033 := HeckeWeil.Money.payLeft _ _ _ (qq1027 + qq1032) _ qq1031
   have qq1034 := HeckeWeil.Money.payRight _ _ _ qq630 _ (@HeckeWeil.Money.payLeft 1774592000 _ qq632 qq636 qq399 (@HeckeWeil.Money.payRight 1774592000 _ _ qq631 qq399 (@HeckeWeil.Money.payLeaf 0 1774592000 qq399)))
   let qq1035 := qq918 + qq623
   let qq1036 := qq959 + qq1035
   let qq1037 := qq1011 + qq1036
   have qq1038 := HeckeWeil.Money.payRight _ _ _ qq1037 _ (HeckeWeil.Money.payLeft _ _ _ qq1032 _ qq1034)
   have qq1040 := HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1041 := HeckeWeil.Money.payLeft _ _ _ qq1024 _ (HeckeWeil.Money.payRight _ _ _ qq639 _ qq1040)
   have qq1042 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1041
   have qq1043 := HeckeWeil.Money.payRight _ _ _ qq1037 _ (HeckeWeil.Money.payRight _ _ _ qq638 _ qq1042)
   have qq1044 := HeckeWeil.Money.payRight _ _ _ qq1010 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 qq856 _ qq870 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 _ _ qq605 _
     (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984836120473457884937531567266675532411100606714244270 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984594575527026300125629808518134909845538963446009006 _)))
   let qq1045 := qq639 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1046 := HeckeWeil.Money.payLeft _ _ _ (qq638 + (qq1045 + qq1024 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) _ (HeckeWeil.Money.payLeft _ _ _ qq1036 _ qq1044)
   have qq1050 := HeckeWeil.Money.payRight _ _ _ qq1045 _ (HeckeWeil.Money.payLeft _ _ _ qq643 _ qq991)
   have qq1051 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1050
   let qq1052 := qq1010 + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309337395199999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639570160253276 (Real.log 1) + qq605 + qq870)
   have qq1053 := HeckeWeil.Money.payRight _ _ _ (qq1052 + qq1036) _ (HeckeWeil.Money.payRight _ _ _ qq638 _ qq1051)
   have qq1054 := HeckeWeil.Money.payLeft _ _ _ qq1035 _ (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ _ qq617 qq45
     (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780821634117632 _ _ qq612 qq45 (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780835845050368 120772473215792405950879374270311282780821634117632 qq45)))
   let qq1055 := qq638 + (qq1045 + qq644 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1056 := HeckeWeil.Money.payLeft _ _ _ qq1055 _ (HeckeWeil.Money.payRight _ _ _ qq1052 _ qq1054)
   have qq1058 := HeckeWeil.Money.payRight _ _ _ qq1010 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 qq606 _ qq870 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 _ _ qq605 _
     (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 _)))
   let qq1059 := HeckeWeil.Money.scale 241544946431584811901758748540622565561657479168000 qq45 + qq612 + qq617 + qq1035
   have qq1060 := HeckeWeil.Money.payLeft _ _ _ qq1055 _ (HeckeWeil.Money.payLeft _ _ _ qq1059 _ qq1058)
   let qq1061 := qq606 + qq870
   have qq1062 := HeckeWeil.Money.payLeaf 17760116736 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1063 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1062
   have qq1064 := HeckeWeil.Money.payLeft _ _ _ qq1061 _ (HeckeWeil.Money.payRight _ _ _ qq1009 _ qq1063)
   have qq1065 := HeckeWeil.Money.payLeft _ _ _ qq1055 _ (HeckeWeil.Money.payLeft _ _ _ qq1059 _ qq1064)
   let qq1066 := qq1009 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319802840243374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1061 + qq1059
   have qq1067 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 1 (qq1010 + qq1061 + qq1059 + qq1055)
     (qq1066 + qq1055) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1065
   have qq1068 := HeckeWeil.Money.payLeaf 0 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319785080126638 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1069 := HeckeWeil.Money.payLeft _ _ _ qq644 _ (HeckeWeil.Money.payRight _ _ _ qq639 _ qq1068)
   have qq1070 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1069
   have qq1071 := HeckeWeil.Money.payRight _ _ _ qq1066 _ (HeckeWeil.Money.payRight _ _ _ qq638 _ qq1070)
   have qq1072 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1067 qq1071
   have qq1074 := HeckeWeil.Money.payLeft _ _ _ qq1035 _ (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780825190400000 qq613 _ qq617 qq45
     (@HeckeWeil.Money.payLeft 120772473215792405950879374270311282780825190400000 _ _ qq612 qq45 (@HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780832288768000 120772473215792405950879374270311282780825190400000 qq45)))
   let qq1075 := qq648 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1061
   let qq1076 := qq638 + (qq645 + (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 1774592000
     (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 17760116736 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
   have qq1077 := HeckeWeil.Money.payLeft _ _ _ qq1076 _ (HeckeWeil.Money.payRight _ _ _ qq1075 _ qq1074)
   have qq1078 := HeckeWeil.Money.payLeaf 1207724732157924059508793742703112827808216341176320000000000000000000000000000000000000000000000000120772473215792405950879374270311282780825190400000 120772473215792405950879374270311282780825190400000 1
   have qq1079 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq1078)
   have qq1080 := HeckeWeil.Money.payLeft _ _ _ qq1059 _ (HeckeWeil.Money.payLeft _ _ _ qq1061 _ qq1079)
   have qq1081 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1077 (HeckeWeil.Money.payLeft _ _ _ qq1076 _ qq1080)
   have qq1082 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697599999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319802840243374 15458876571621427961712559906599844195945624371200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1083 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1082
   have qq1084 := HeckeWeil.Money.payLeft _ _ _ qq1061 _ (HeckeWeil.Money.payRight _ _ _ qq1009 _ qq1083)
   have qq1085 := HeckeWeil.Money.payLeft _ _ _ qq1076 _ (HeckeWeil.Money.payLeft _ _ _ qq1059 _ qq1084)
   let qq1086 := qq1066 + qq1076
   have qq1087 := HeckeWeil.Money.payScale 120772473215792405950879374270311282780825190400000 128 qq1086 (qq1009 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1061 + qq1059 + qq1076) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1085
   have qq1088 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1081 (HeckeWeil.Money.payNeg _ _ _ _ qq1087)
   let qq1089 := qq618 + qq1035
   have qq1090 := HeckeWeil.Money.payScale 354918400000 340282366920938463463374607431768211456 (qq1075 + qq1089 + qq1076) qq1086 qq294 qq1088
   have qq1091 := HeckeWeil.Money.payLeft _ _ _ qq1076 _ (@HeckeWeil.Money.payLeft 354918400000 qq1075 _ qq1089 qq41 (@HeckeWeil.Money.payLeft 354918400000 _ _ qq1061 qq41 (@HeckeWeil.Money.payLeft 354918400000 qq648 qq650 _ qq41 qq610)))
   have qq1093 := HeckeWeil.Money.payRight _ _ _ qq606 _ (@HeckeWeil.Money.payRight 3549184000 qq608 _ qq607 qq38 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ qq38 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 qq38)))
   let qq1094 := qq650 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1095 := HeckeWeil.Money.payLeft _ _ _ qq1089 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1093)
   have qq1096 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265427211443374 3549184000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1097 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1096
   have qq1098 := HeckeWeil.Money.payLeft _ _ _ qq609 _ (HeckeWeil.Money.payRight _ _ _ qq650 _ qq1097)
   have qq1099 := HeckeWeil.Money.payLeft _ _ _ qq1076 _ (HeckeWeil.Money.payLeft _ _ _ qq1089 _ qq1098)
   let qq1100 := qq650 + (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265430760627374
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq609
   have qq1101 := HeckeWeil.Money.payScale 3549184000 1 (qq1094 + qq609 + qq1089 + qq1076) (qq1100 + qq1089 + qq1076) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1099
   have qq1102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184000 qq410)
   have qq1103 := HeckeWeil.Money.payRight _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq623 _ qq1102)
   have qq1104 := HeckeWeil.Money.payLeft _ _ _ qq1076 _ (HeckeWeil.Money.payRight _ _ _ qq1100 _ qq1103)
   have qq1105 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1101 qq1104
   have qq1107 := HeckeWeil.Money.payLeaf 8880058368 8880058368 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have qq1108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3556282368 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1107
   have qq1109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ qq1108
   have qq1110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1774592000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq1109
   have qq1111 := HeckeWeil.Money.payRight _ _ _ qq638 _ (HeckeWeil.Money.payRight _ _ _ qq645 _ qq1110)
   let qq1112 := qq1100 + qq625
   let qq1113 := qq1112 + qq647
   have qq1114 := HeckeWeil.Money.payScale 2167983 4096 qq1113 (qq1112 + qq1076) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1112 _ qq1111)
   have qq1115 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654668697600000000000000000000000000000000000000000000000000000174224571863520493293247799005065324265430760627374 41239372626 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780821634117632
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1115
   have qq1117 := HeckeWeil.Money.payLeft _ _ _ qq609 _ (HeckeWeil.Money.payRight _ _ _ qq650 _ qq1116)
   have qq1118 := HeckeWeil.Money.payLeft _ _ _ qq647 _ (HeckeWeil.Money.payLeft _ _ _ qq625 _ qq1117)
   have qq1119 := HeckeWeil.Money.payScale 2167983 19022 qq1113 qq651 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1118
   have qq1126 := fun (qq567 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq294 ≤ qq41) (qq568 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (qq569 : qq60 ≤ qq45) (qq570 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (qq571 : qq60 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq62)
     (qq572 : qq395 = qq396 + qq397) (qq573 : qq399 = Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) + qq395) (qq574 : qq402 = qq403 + qq45) (qq575 : qq404 = qq405 + qq406) (qq576 : qq408 ≤ qq399)
     (qq577 : HeckeWeil.Money.scale 1000 qq403 = HeckeWeil.Money.scale 1 qq409) (qq578 : qq406 ≤ qq402) (qq579 : qq409 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq45) (qq580 : qq410 = Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) + qq411) (qq581 : qq412 = qq45 + qq413) (qq582 : qq411 = qq414 + qq412) (qq583 : qq38 = qq415) (qq584 : qq413 = qq416) (qq585 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq62) (qq586 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq587 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq588 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (qq589 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq590 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq591 : Real.log (HeckeWeil.Money.NormLemma.qp 63 0) = HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (qq592 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) (qq593 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq594 : Real.log 1 = 0) (qq595 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq596 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq597 : qq397 = qq417) (qq598 : qq405 = -qq45) (qq599 : qq396 = -qq418) (qq600 : qq418 = HeckeWeil.Money.scale 6 qq33) (qq601 : qq408 = qq419) (qq602 : qq36 = -qq33) (qq603 : qq33 = HeckeWeil.Money.scale 100 qq41) =>
     have qq657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq652 (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq656) (HeckeWeil.Money.flipEq _ _ qq603) :); have qq665 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq662
     (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq664) (HeckeWeil.Money.flipEq _ _ qq602) :); have qq675 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq672 qq674 (HeckeWeil.Money.flipEq _ _ qq601) :);
     have qq689 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq686 (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq688) (HeckeWeil.Money.flipEq _ _ qq600) :); have qq690 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq657 qq665)
     (HeckeWeil.Money.stepLL _ _ _ qq675 qq689) :); have qq699 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq647 _ qq693) qq698 (@HeckeWeil.Money.weakenEq qq396 _ qq599) :);
     have qq708 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq704 (HeckeWeil.Money.payNeg _ _ _ _ qq707) (HeckeWeil.Money.weakenEq _ _ qq598) :); have qq725 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq714 qq724
     (HeckeWeil.Money.weakenEq _ _ qq597) :); have qq739 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq733 qq738 (@HeckeWeil.Money.flipEq _ _ qq596) :); have qq743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq737 qq742
     (@HeckeWeil.Money.flipEq _ _ qq595) :); have qq744 := (HeckeWeil.Money.stepLL _ _ _ qq725 (HeckeWeil.Money.stepLL _ _ _ qq739 qq743) :); have qq745 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq699 qq708) qq744 :);
     have qq753 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 120772473215792405950879374270311282780814528651264 _) qq752 (HeckeWeil.Money.flipEq _ _ qq594) :); have qq773 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq757 qq772
     (@HeckeWeil.Money.weakenEq _ _ qq592) :); have qq784 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq756 _ qq771) qq783 (@HeckeWeil.Money.weakenEq _ _ qq591) :); have qq797 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 1774592000 qq764 qq765 _ _ qq763) qq796 (@HeckeWeil.Money.weakenEq _ _ qq590) :); have qq811 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq789 _ qq799) qq810
     (@HeckeWeil.Money.weakenEq _ _ qq589) :); have qq812 := (HeckeWeil.Money.stepLL _ _ _ qq784 (HeckeWeil.Money.stepLL _ _ _ qq797 qq811) :); have qq813 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq753 qq773) qq812 :);
     have qq836 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq817 qq835 (@HeckeWeil.Money.weakenEq _ _ qq588) :); have qq847 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq825 _ qq834) qq846
     (@HeckeWeil.Money.weakenEq _ _ qq587) :); have qq862 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq849) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq855 qq861) (HeckeWeil.Money.weakenEq _ _ qq584) :);
     have qq867 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq864 qq861) (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq866) (HeckeWeil.Money.flipEq _ _ qq583) :); have qq882 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq827 _ qq873) qq881 (@HeckeWeil.Money.weakenEq qq411 _ qq582) :); have qq883 := (HeckeWeil.Money.stepLL _ _ _ qq862 (HeckeWeil.Money.stepLL _ _ _ qq867 qq882) :);
     have qq884 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq836 qq847) qq883 :); have qq885 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq690 qq745) (HeckeWeil.Money.stepLL _ _ _ qq813 qq884) :);
     have qq894 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq880 qq893 (@HeckeWeil.Money.weakenEq qq412 _ qq581) :); have qq908 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq899 qq907 (@HeckeWeil.Money.weakenEq qq410 _ qq580) :);
     have qq923 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq912 qq922 (@HeckeWeil.Money.weakenEq qq409 _ qq579) :); have qq937 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq930 qq936 (@HeckeWeil.Money.weakenEq _ _ qq577) :);
     have qq938 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq894 qq908) (HeckeWeil.Money.stepLL _ _ _ qq923 qq937) :); have qq942 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 7098368000 _ _ qq926 qq404 (@HeckeWeil.Money.payLeft 7098368000 _ _ qq826 qq404 (@HeckeWeil.Money.payLeft 7098368000 _ qq720 qq935 qq404 qq717))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq939 qq941)
     (@HeckeWeil.Money.weakenEq qq404 _ qq575) :); have qq956 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq926 _ qq946) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq953 qq955)
     (@HeckeWeil.Money.weakenEq qq402 _ qq574) :); have qq969 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq960 _ qq958) qq968 (@HeckeWeil.Money.weakenEq qq399 _ qq573) :);
     have qq979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq967 qq978 (@HeckeWeil.Money.weakenEq qq395 _ qq572) :); have qq995 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq984 qq989) qq994
     (@HeckeWeil.Money.flipEq qq60 _ qq571) :); have qq996 := (HeckeWeil.Money.stepLL _ _ _ qq969 (HeckeWeil.Money.stepLL _ _ _ qq979 qq995) :); have qq997 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq942 qq956) qq996 :); have qq1014 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1005 qq1013 qq593 :); have qq1022 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1019 qq1021 qq585 :);
     have qq1029 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1012 _ qq1025) qq1028 qq578 :); have qq1039 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1033 qq1038 qq576 :);
     have qq1047 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1043 qq1046 qq570 :); have qq1048 := (HeckeWeil.Money.stepLT _ _ _ qq1029 (HeckeWeil.Money.stepLT _ _ _ qq1039 qq1047) :); have qq1049 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepTL _ _ _ qq1014 qq1022) qq1048 :); have qq1057 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1053 qq1056 qq569 :); have qq1073 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1060 qq1072 qq568 :);
     have qq1092 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1090 qq1091 qq567 :); have qq1120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1114 qq1119 qq586 :); have qq1125 := (fun (qq604 : qq38 ≤ qq420) =>
     have qq1106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1076 _ qq1095) qq1105 qq604 :); have qq1121 := (HeckeWeil.Money.stepLL _ _ _ qq1092 (HeckeWeil.Money.stepLL _ _ _ qq1106 qq1120) :);
     have qq1122 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1057 qq1073) qq1121 :); have qq1123 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq938 qq997)
     (HeckeWeil.Money.stepTT _ _ _ qq1049 qq1122) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq885 qq1123) :) :); (HeckeWeil.Money.refuteLe _ _ qq1125 :)
   have qq1132 := HeckeWeil.Money.payLeft _ _ _ qq328 _ (HeckeWeil.Money.payLeaf 2 2 qq5)
   have qq1133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq312 + qq320) _ qq1132
   have qq1134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq5) _ (HeckeWeil.Money.payLeaf 2 2 qq310)
   have qq1135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq312 + qq320) _ qq1134
   have qq1136 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1133 qq1135
   let qq1138 := HeckeWeil.Money.scale 4 qq310
   have qq1139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq5 + qq1138) _ qq342
   have qq1140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq37 + qq318) _ (HeckeWeil.Money.payLeaf 0 2 qq312)
   have qq1141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq5 + qq1138) _ qq1140
   let qq1144 := qq322 + qq328
   have qq1145 := HeckeWeil.Money.payScale 1 2 (qq1144 + qq358) (qq1144 + qq355) qq55 (@HeckeWeil.Money.payRight 2 qq358 qq355 _ qq55 (@HeckeWeil.Money.payRight 2 _ _ qq319 qq55 (@HeckeWeil.Money.payRight 2 qq318 qq350 qq354 qq55
     (HeckeWeil.Money.payLeaf 2 2 qq55))))
   have qq1146 := HeckeWeil.Money.payRight _ _ _ qq1144 _ (@HeckeWeil.Money.payRight 1 _ qq320 qq319 qq37 (@HeckeWeil.Money.payLeft 1 qq354 _ qq318 qq37 (@HeckeWeil.Money.payLeaf 1 1 qq37)))
   have qq1151 := fun (qq1127 : qq312 = qq312) (qq1128 : qq37 < qq312) (qq1129 : qq5 ≤ qq55) (qq1130 : qq328 < qq37) => have qq1137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq321 _ qq312
     (@HeckeWeil.Money.payLeft 2 _ qq319 qq320 qq312 (@HeckeWeil.Money.payLeaf 0 2 qq312))) qq1136 (HeckeWeil.Money.weakenEq _ _ qq1127) :); have qq1142 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1139 qq1141 qq1128 :);
     have qq1143 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq310 (@HeckeWeil.Money.payLeft 2 _ _ _ qq310 (@HeckeWeil.Money.payRight 2 qq328 qq1138 qq322 qq310 (HeckeWeil.Money.payLeaf 2 2 qq310))))
     (@HeckeWeil.Money.payRight 1 _ qq355 _ qq37 (HeckeWeil.Money.payRight _ _ _ qq319 _ qq351)) qq1130 :); have qq1150 := (fun (qq1131 : qq318 < qq37) => have qq1147 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1145 qq1146 qq1131 :);
     have qq1148 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 2 _ _ _ qq5 qq55 (@HeckeWeil.Money.payLeft 2 _ _ _ qq5 (@HeckeWeil.Money.payLeft 2 qq322 _ qq1138 qq5 (HeckeWeil.Money.payLeaf 2 2 qq5)))
     (@HeckeWeil.Money.payRight 2 _ _ _ qq55 (HeckeWeil.Money.payRight _ _ _ qq319 _ qq347)) qq1129) (HeckeWeil.Money.stepTT _ _ _ qq1143 qq1147) :); have qq1149 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq1137 qq1142) qq1148 :); (HeckeWeil.Money.crash _ qq1149 :) :); (HeckeWeil.Money.refuteLt _ _ qq1150 :)
   have qq1152 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq141) (scale_pos q)
   have qq1153 := HeckeWeil.Money.DB.logPosLe _ _ qq141 (HeckeWeil.Money.weakenEq _ _ qq140)
   have qq1154 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq31 50) (HeckeWeil.Money.relax _ _ (scale_pos q))
   have qq1155 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have qq1156 := HeckeWeil.Money.LogConst.splitLog 15624 624 1 24 rfl
   have qq1157 := HeckeWeil.Money.LogConst.splitLog 999999 15624 1 63 rfl
   have qq1158 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq58)
   have qq1159 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 3 : ℝ) :)
   have qq1160 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 2)
   have qq1161 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 2
   have qq1162 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1161 (HeckeWeil.Money.NormLemma.qp_pow 9 0 3 999 0 rfl)
   have qq1163 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1160 qq1162)
   have qq1164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1163) (HeckeWeil.Money.NormLemma.qp_inv 999 0)
   have qq1165 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1164
   have qq1166 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 999)
   have qq1167 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1159 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1165 qq1166)
   have qq1168 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 3) qq1167
   have qq1169 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq371 qq372) qq1168
   have qq1170 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1169 (HeckeWeil.Money.NormLemma.rr qq41)
   have qq1171 := HeckeWeil.Money.Translate.r_le _ (@HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (Param.L u) 0.001) (Param.h u)) _ _ (HeckeWeil.Money.NormLemma.rr qq391) qq1170
   have qq1172 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have qq1173 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have qq1174 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have qq1175 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1172 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1173 qq1174)
   have qq1176 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) qq1175
   have qq1177 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1176
   have qq1178 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999 0)
   have qq1179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 6) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1177 qq1178)
   have qq1180 := HeckeWeil.Money.Translate.rpowN (qq391 / Param.h u) 4
   have qq1181 := HeckeWeil.Money.NormLemma.tr _ (qq391 * qq390) _ (HeckeWeil.Money.Translate.rdiv qq391 (Param.h u)) (HeckeWeil.Money.NormLemma.ticomm qq391 qq390)
   have qq1182 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq1181 (HeckeWeil.Money.NormLemma.qp_nat 3)
   have qq1183 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1182 (HeckeWeil.Money.NormLemma.rpnat qq392 3)
   have qq1184 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1179 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1180 qq1183)
   have qq1185 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 6))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 6) (@HeckeWeil.Money.NormLemma.tr _ _ qq389
     (@HeckeWeil.Money.NormLemma.co₂ _ _ qq32 _ _ qq368 (HeckeWeil.Money.NormLemma.qp_nat 5)) (@HeckeWeil.Money.NormLemma.rpnat qq32 5))
   have qq1186 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq1184 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1185)
   have qq1187 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1186 (@HeckeWeil.Money.NormLemma.tr _ _ qq398 (@HeckeWeil.Money.NormLemma.tiass _ qq393 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq394 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm qq393 _)))
   have qq1188 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) qq1187
   have qq1189 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) qq1188
   have qq1190 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1189 (HeckeWeil.Money.NormLemma.ti1' qq398)
   have qq1191 := HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq407 (@HeckeWeil.Money.Translate.rpowN qq29 _) (@HeckeWeil.Money.NormLemma.tr _ _ qq407 (@HeckeWeil.Money.NormLemma.co₂ _ qq29 qq29 _ _
     (HeckeWeil.Money.NormLemma.rr qq29) (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq29 1))) qq1190
   have qq1193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 qq41)
   have qq1198 := fun (qq1194 : qq390 < 0) => have qq1197 := (fun (qq1195 : 0 ≤ qq41) => have qq1196 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq41) qq1195 :); (HeckeWeil.Money.absurdLe _ _ qq1196 qq1194 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq1197 :)
   have qq1207 := fun (qq1202 : qq392 < 0) (qq1203 : 0 ≤ qq390) => have qq1206 := (fun (qq1204 : 0 ≤ qq391) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq1203 qq1204) qq1202 :); (HeckeWeil.Money.refuteLe _ _ qq1206 :)
   have qq1213 := fun (qq1209 : 0 ≤ qq390) => have qq1212 := (fun (qq1210 : qq41 < 0) => have qq1211 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq41) qq1210 :); (HeckeWeil.Money.absurdLt _ _ qq1211 qq1209 :) :);
     (HeckeWeil.Money.refuteLt _ _ qq1212 :)
   have qq1216 := fun (qq1199 : qq41 ≤ qq391) (qq1200 : qq392 < 0) => have qq1215 := (fun (qq1201 : 0 ≤ qq390) => have qq1208 := (HeckeWeil.Money.protectCut _ qq1207 qq1200 qq1201 :); have qq1214 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.protectCut _ qq1213 qq1201) qq1199 :); (HeckeWeil.Money.badPair _ _ qq1208 qq1214 :) :); (HeckeWeil.Money.refuteLe _ _ qq1215 :)
   have qq1220 := HeckeWeil.Money.payRight _ _ _ qq69 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
   have qq1221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 qq41)
   have qq1222 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr qq31)
   have qq1228 := fun (qq1223 : qq41 < 0) (qq1224 : 0 ≤ qq31) => have qq1227 := (fun (qq1225 : qq31 ≤ 0) => have qq1226 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ qq1224 qq1225) :);
     (HeckeWeil.Money.badPair _ _ qq1223 qq1226 :) :); (HeckeWeil.Money.refuteLe _ _ qq1227 :)
   have qq1229 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq31)
   have qq1234 := fun (qq1192 : ¬0 ≤ qq391 / Param.h u) => have qq1217 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ qq392 (@HeckeWeil.Money.NormLemma.rr _) qq1181) qq1192) :);
     have qq1218 := (HeckeWeil.Money.protectCut _ qq1198 (HeckeWeil.Money.protectCut _ qq1216 h qq1217) :); have qq1219 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1193 (@HeckeWeil.Money.payZero 1 _) qq1218 :);
     have qq1230 := (HeckeWeil.Money.protectCut _ qq1228 qq1218 qq1229 :); have qq1231 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right qq31) HeckeWeil.Money.DB.onePos
     (HeckeWeil.Money.Translate.unitP _ qq1222 qq1230) :); have qq1232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1220 qq1221 qq1231 :); have qq1233 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _
     (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) (HeckeWeil.Money.flipEq _ _ Real.log_one)) (HeckeWeil.Money.stepTL _ _ _ qq1219 qq1232) :); (HeckeWeil.Money.crash _ qq1233 :)
   have qq1235 := Real.coe_toNNReal _ (Classical.byContradiction qq1234)
   have qq1236 := @congrArg _ Prop _ _ (fun _a => qq29 ^ 2 ≤ 1 * (OfScientific.ofScientific 1 false 6 * _a ^ 4 / Param.P u ^ 6) :) qq1235
   have qq1237 := @congrArg _ Prop _ _ (fun _a => qq29 ^ 2 ≤ _a * (OfScientific.ofScientific 1 false 6 * NNReal.toReal (Real.toNNReal (qq391 / Param.h u)) ^ 4 / Param.P u ^ 6) :) one
   have qq1238 := @gaussian_clip_weighted _ _ qqi2 _ _ _ _ (@Meter.law_f u _ _ X qqi1 m hr) (@rate_nonneg X qqi1.toWBTCone.toAxis) (Param.P_pos u)
   have qq1239 := HeckeWeil.Money.Translate.yes _ _ qq1191 (Eq.mp qq1236 (Eq.mp qq1237 qq1238))
   have qq1240 := @dist_nonneg X qqi1.toWBTCone.toPseudoMetricSpace (Meter.f m u r) (clip (Meter.f m u r) (-Param.P u) (Param.P u))
   have qq1241 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq1249 := fun (qq28 : ¬qq30 ≤ qq3 / Param.P u) => have qq380 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq379 qq28) :); have qq1242 := (HeckeWeil.Money.protectCut _ qq552 (HeckeWeil.Money.protectCut _ qq566)
     (HeckeWeil.Money.protectCut _ qq1126) (HeckeWeil.Money.protectCut _ qq1151) qq240 qq278 qq254 qq159 qq143 (HeckeWeil.Money.DB.mulLogP _ _ qq1152) (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q)) qq1152 qq1153 qq1154
     (HeckeWeil.Money.DB.rpLog _ _ _ qq275 qq276) (@HeckeWeil.Money.DB.logPosLe _ qq58 (@Real.exp_pos _) qq191) qq1155 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 624 24 2 0 rfl) qq1156 (HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl) qq1157 HeckeWeil.Money.LogConst.upper Real.log_one qq1158 h
     (HeckeWeil.Money.Translate.yes _ _ qq1171 k) qq1239 qq386 qq380 qq1240 (@Real.log_exp _) qq1241 (HeckeWeil.Money.DB.powLog qq392 4) (Real.log_inv qq41) (Real.log_inv qq389) (HeckeWeil.Money.DB.powLog qq32 6)
     (HeckeWeil.Money.DB.powLog qq29 2) (Real.log_inv qq48) (HeckeWeil.Money.DB.powLog qq32 2) (HeckeWeil.Money.NormLemma.rr qq312) (Real.log_inv qq32) (HeckeWeil.Money.DB.powLog qq31 100) :);
     have qq1243 := (HeckeWeil.Money.protectCut _ qq365 (HeckeWeil.Money.DB.mulScale 99 0 qq309) (HeckeWeil.Money.NormLemma.rr qq312) qq380 qq386 (HeckeWeil.Money.DB.mulPP _ _ qq142 (scale_pos q)) qq1242 :);
     have qq1244 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq37) _ qq318 _ (@HeckeWeil.Money.Bridge.dyadic _ qq55 qq56 (@HeckeWeil.Money.Bridge.right qq55) 1) (HeckeWeil.Money.DB.mulPP _ _ qq142
     (scale_pos q)) qq1243 :); have qq1245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ qq293 qq38 (@HeckeWeil.Money.payRight 1733 qq40 qq257 _ qq38
     (@HeckeWeil.Money.payRight 1733 _ qq147 qq35 qq38 qq133))) qq305 qq1244 :); have qq1246 := (HeckeWeil.Money.stepLL _ _ _ qq280 (HeckeWeil.Money.stepLL _ _ _ qq297 qq1245) :); have qq1247 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepTT _ _ _ qq241 qq256) qq1246 :); have qq1248 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq101 qq145) (HeckeWeil.Money.stepTT _ _ _ qq216 qq1247) :); (HeckeWeil.Money.crash _ qq1248 :)
   have qq1250 := Eq.mpr (id qq27) (Classical.byContradiction qq1249)
   have qq1251 := Eq.mpr (id qq21) (Eq.mpr (id qq23) (Eq.mpr (id qq25) qq1250))
   have qq1252 := Eq.mpr (id qq15) (Eq.mpr (id qq17) (Eq.mpr (id qq19) qq1251))
   have qq1253 := Eq.mpr (id qq9) (Eq.mpr (id qq10) (Eq.mpr (id qq12) qq1252))
   have qq1254 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have qq1255 := @covariant_swap_add_of_covariant_add _ _ _ qq1254
   have qq1256 := @Levels.dist_round_clip (grid u q) _ _ (@CutAPI.cuts instCutAPI X qqi1) (shift (dil qq1 (Meter.f m u r)) (-cash u q))
   have qq1257 := @add_le_add_left _ _ _ qq1255 _ _ qq1256 (dist (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (Levels.lo (grid u q)) (Levels.hi (grid u q))) (shift (dil qq1 (Meter.f m u r)) (-cash u q)))
   have qq1258 := LE.le.trans qq1257 (Eq.mpr (id qq6) (Eq.mpr (id qq8) qq1253))
   have qq1259 := @dist_triangle X qqi1.toWBTCone.toPseudoMetricSpace (charge u q (Meter.f m u r)) (clip (shift (dil qq1 (Meter.f m u r)) (-cash u q)) (Levels.lo (grid u q)) (Levels.hi (grid u q))) (shift (dil qq1 (Meter.f m u r))
     (-cash u q))
   exact Eq.mpr (id qq4) (LE.le.trans qq1259 qq1258))

end Chi
end OAI.NumberTheory.ShaFiniteness
