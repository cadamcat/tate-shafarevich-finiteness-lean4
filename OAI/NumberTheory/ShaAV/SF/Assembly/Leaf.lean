-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Access
public import OAI.NumberTheory.ShaAV.SF.Assembly.Experiment
public import OAI.NumberTheory.ShaFiniteness.Assembly.Near
public import OAI.NumberTheory.ShaAV.SF.Assembly.Geometry
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Assembly.Leaf; see also credits in ShaFiniteness. -/

/-!
# A leaf trial and change to the actual charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

/-- A batch at a leaf scale in the fixed model. -/
structure LeafV (a : ActDataV u) (n k : ℕ) extends ExperimentV a n k where
  S : Model a.script
  menu : targetMenu ≤ S.menu
  T : TensorModel (hereV S)
  time : ℚ

namespace LeafV
variable (x : LeafV a n k)

abbrev scene : SceneV a where
  S := x.S
  menu := x.menu
  q := x.time
  M := WordV u n k
  α := TagsV u n k
  l := x.l
  tag := x.read
  balanced := x.balanced
  entropy_lo := x.entropy.1
  entropy_hi := x.entropy.2

abbrev site := hereV x.S
abbrev s := scale x.time

lemma pos : 0 < x.s := scale_pos _

abbrev signal : x.S.State := signalV x.site x.l

lemma show_signal :
    x.scene.showFlag x.signal = dil (shrinkV u) (x.scene.showFlag x.scene.signal) := by
  have e : x.signal = dil (shrinkV u) x.scene.signal :=
    (dil_dil (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 : ℝ := Nat.cast u.Y
                  have q3 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 3)
                  have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.rpnat q2 3)
                  have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 4) q4
                  have q6 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q5)
                  have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q6 (HeckeWeil.Money.NormLemma.ti1' ((q2 ^ 4)⁻¹ :))
                  have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 4 :)) q7
                  have q9 := HeckeWeil.Money.Translate.r_le _ (shrinkV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q8
                  have q11 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q2 ^ 4 :)) (HeckeWeil.Money.DB.evenNN q2 2)
                  have q12 := fun (q1 : ¬0 ≤ shrinkV u) => have q10 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q9 q1) :); (HeckeWeil.Money.badPair _ _ q10 q11 :)
                  exact Classical.byContradiction q12)) (by positivity) _).symm
  rw [e]
  exact (x.S.embed_realize x.scene.slot).toPush.push_dil ..

lemma len_signal : len x.signal = 0 :=
  Assembly.len_signalV x.site x.l

lemma cheap_signal : Lives x.S.cheapLattice x.signal := by
  apply Lives.dil
  exact x.S.cheap_read _

lemma near : Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash := by
  have e (v) : x.scene.target v = dil x.s (x.test x.site v) := by
    unfold SceneV.target SceneV.marker Meter.f ExperimentV.test testRV multiplierV Param.ratio
    rw [dil_dil (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3
                     let q2 := scale (scene x).q
                     let q3 := q2 * ParamV.P u * ParamV.L u
                     have q4 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have q5 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                     have q6 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q4 q5)
                     let q7 : ℝ := Nat.cast (Param.r u.base)
                     have q8 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
                     have q9 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ q8
                     have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q7)) _ q9
                     have q11 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
                     have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ q11
                     have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q7)) _ q12
                     have q14 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                     have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                     have q16 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q15
                     have q17 := HeckeWeil.Money.Translate.yes _ _ q16 (Param.r_eq u.base)
                     have q18 := HeckeWeil.Money.DB.logPosLe _ _ q14 (HeckeWeil.Money.flipEq _ _ q17)
                     have q19 := HeckeWeil.Money.payLe _ _ _ _ _ _ q13 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) q18
                     have q20 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q13 q6) q19
                     let q22 := Real.log q7 * (ParamV.P u * q2)
                     have q27 := fun (q21 : q22 < 0) (q23 : 0 ≤ ParamV.P u * q2) => have q26 := (fun (q24 : 0 ≤ Real.log q7) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNN _ _ q24 q23) q21 :);
                       (HeckeWeil.Money.refuteLe _ _ q26 :)
                     have q32 := fun (q28 : HeckeWeil.Money.NormLemma.qp 99 0 * q22 < 0) => have q31 := (fun (q29 : 0 ≤ q22) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q22 _
                       (@HeckeWeil.Money.DB.scaleSame 99 0 q22) q29) q28 :); (HeckeWeil.Money.refuteLe _ _ q31 :)
                     have q33 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Real.log q7)) (HeckeWeil.Money.NormLemma.qp_nat 99)
                     have q34 := HeckeWeil.Money.NormLemma.ticomm (Real.log q7) (HeckeWeil.Money.NormLemma.qp 99 0)
                     have q35 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q2 (ParamV.P u)) (HeckeWeil.Money.NormLemma.tr _ _ _ q33 q34)
                     have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ q35 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ _ _))
                     have q37 := HeckeWeil.Money.Translate.r_le _ q3 _ _ (HeckeWeil.Money.NormLemma.rr 0) q36
                     have q39 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                       (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q7 99))
                     have q40 := HeckeWeil.Money.Translate.r_le _ _ _ _ q39 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                     have q41 := HeckeWeil.Money.Translate.yes _ _ q40 (@And.left _ _ (@ParamV.P_bounds u))
                     have q42 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q7 50) q41
                     have q43 := HeckeWeil.Money.relax _ _ (scale_pos ((scene x).q))
                     have q45 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow
                       (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q7))
                     have q46 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) (Real.log q7) + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                       (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
                     have q55 := fun (q47 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q48 : HeckeWeil.Money.scale 10000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q50 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q47 :);
                       have q51 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                       (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q48 :); have q54 := (fun (q49 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                       have q52 := (HeckeWeil.Money.stepTL _ _ _ q51 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q49) :);
                       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q50 q52) :) :); (HeckeWeil.Money.refuteLe _ _ q54 :)
                     have q56 := HeckeWeil.Money.protectCut _ q55 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                     have q57 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                     have q59 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q58
                     have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ q59 (@HeckeWeil.Money.NormLemma.ti1' _)
                     have q61 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q60
                     have q62 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q61) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.base.t))
                     have q63 := HeckeWeil.Money.Translate.yes _ _ q62 (Param.t_big u.base)
                     have q64 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q63
                     have q65 := HeckeWeil.Money.payLt _ _ _ _ _ _ q46 q10 (HeckeWeil.Money.DB.mulPP _ _ q56 q64)
                     have q68 := fun (q1 : ¬0 ≤ q3) => have q38 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q37 q1) :); have q44 := (HeckeWeil.Money.protectCut _ q27 (HeckeWeil.Money.protectCut _ q32 q38)
                       (HeckeWeil.Money.DB.mulNN _ _ q42 q43) :); have q66 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q45 q46 q44) q65 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q20 q66) :)
                     exact Classical.byContradiction q68)) (by positivity), dil_dil x.pos.le (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q3 := Real.log (Nat.cast (Param.r u.base))
                                                                                                  let q4 := √q3
                                                                                                  let q5 := q4⁻¹
                                                                                                  have q9 := fun (q2 : 0 < q5) => have q8 := (fun (q6 : q4 ≤ 0) => have q7 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q4) q6 :);
                                                                                                    (HeckeWeil.Money.absurdLe _ _ q7 q2 :) :); (HeckeWeil.Money.refuteLe _ _ q8 :)
                                                                                                  let q11 := q3 * ParamV.P u
                                                                                                  let q12 := q5 * q11
                                                                                                  have q17 := fun (q10 : q12 < 0) (q13 : q11 ≤ 0) => have q16 := (fun (q14 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                                                                    (HeckeWeil.Money.DB.mulBB _ _ q14 q13) q10 :); (HeckeWeil.Money.refuteLe _ _ q16 :)
                                                                                                  have q22 := fun (q18 : HeckeWeil.Money.NormLemma.qp 99 0 * q12 < 0) => have q21 := (fun (q19 : 0 ≤ q12) => HeckeWeil.Money.absurdLe _ _
                                                                                                    (@HeckeWeil.Money.DB.Same.nn q12 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q12) q19) q18 :); (HeckeWeil.Money.refuteLe _ _ q21 :)
                                                                                                  have q23 := HeckeWeil.Money.Translate.rdiv (ParamV.P u * ParamV.L u) (√(ParamV.h u))
                                                                                                  have q24 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                                                                    (@HeckeWeil.Money.NormLemma.ticomm q3 _))
                                                                                                  have q25 := HeckeWeil.Money.NormLemma.tr _ _ _ q24 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _)
                                                                                                    (@HeckeWeil.Money.NormLemma.tiass _ q3 _))
                                                                                                  have q26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q25 (HeckeWeil.Money.NormLemma.rr q5)
                                                                                                  have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q11 q5)
                                                                                                    (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q12 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q11 q5)))
                                                                                                  have q28 := HeckeWeil.Money.NormLemma.tr _ (ParamV.P u * (q3 * 100) * q5) _ q23 q27
                                                                                                  have q29 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q28
                                                                                                  have q36 := fun (q31 : q12 < 0) (q32 : 0 ≤ q5) => have q35 := (fun (q33 : 0 ≤ q11) => HeckeWeil.Money.absurdLe _ _
                                                                                                    (HeckeWeil.Money.DB.mulNN _ _ q32 q33) q31 :); (HeckeWeil.Money.refuteLe _ _ q35 :)
                                                                                                  have q37 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) (Real.sqrt_nonneg q3)
                                                                                                  have q45 := fun (q40 : q11 < 0) (q41 : 0 ≤ ParamV.P u) => have q44 := (fun (q42 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _
                                                                                                    (HeckeWeil.Money.DB.mulNN _ _ q42 q41) q40 :); (HeckeWeil.Money.refuteLe _ _ q44 :)
                                                                                                  have q46 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                                                                                  have q47 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _
                                                                                                    (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                                                                    (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                                                                  have q48 := HeckeWeil.Money.Translate.r_le _ _ _ _ q47 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                                                                  have q49 := HeckeWeil.Money.Translate.yes _ _ q48 (@And.left _ _ (@ParamV.P_bounds u))
                                                                                                  have q53 := fun (q1 : ¬0 ≤ ParamV.P u * ParamV.L u / √(ParamV.h u)) => have q30 := (HeckeWeil.Money.refuteLe _ _
                                                                                                    (HeckeWeil.Money.Translate.no _ _ q29 q1) :); have q38 := (HeckeWeil.Money.protectCut _ q36 (HeckeWeil.Money.protectCut _ q22 q30) q37 :);
                                                                                                    have q39 := (HeckeWeil.Money.protectCut _ q17 (HeckeWeil.Money.protectCut _ q22 q30) (HeckeWeil.Money.relax _ _ q38) :);
                                                                                                    have q50 := (HeckeWeil.Money.protectCut _ q45 q38 (HeckeWeil.Money.stepLL _ _ _ q46 q49) :); have q51 := (HeckeWeil.Money.DB.sqrtB _
                                                                                                    (HeckeWeil.Money.relax _ _ q50) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q9 q39) q51 :)
                                                                                                  exact Classical.byContradiction q53))]
    rw [show scale x.scene.q = x.s from rfl, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
    rfl
  apply Near.of_forall
  intro v
  rw [← e]
  refine (x.scene.near v).trans ?_
  rw [show x.scene.q = x.time from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := scale x.time
   let q3 : ℝ := Nat.cast (Param.r u.base)
   let q4 := Real.log q3
   have q13 := fun (q5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q6 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q5 :); have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q6 :); have q12 := (fun (q7 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q10 := (HeckeWeil.Money.stepTL _ _ _ q9 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q7) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q8 q10) :) :); (HeckeWeil.Money.refuteLe _ _ q12 :)
   have q14 := HeckeWeil.Money.protectCut _ q13 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q16
   have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ q17 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q18
   let q20 : ℝ := Nat.cast u.base.t
   have q21 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q19) (HeckeWeil.Money.NormLemma.rr q20)
   have q22 := HeckeWeil.Money.Translate.yes _ _ q21 (Param.t_big u.base)
   have q23 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q22
   let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q20)
   let q26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q20
   have q29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q25) _ (HeckeWeil.Money.payLeaf 0 1 q26)
   have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q29
   have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 1 1 q25)
   have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q31
   have q37 := fun (q24 : q25 = q26) (q27 : q25 ≤ q4) => have q33 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q30 q32 (HeckeWeil.Money.flipEq _ _ q24) :); have q36 := (fun (q28 : q4 < q26) => have q34 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q25 q4 q32 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q27) (@HeckeWeil.Money.payLt 0 _ _ _ q4 q26 (@HeckeWeil.Money.payLeft 1 _ _ _ q4
     (@HeckeWeil.Money.payLeaf 1 1 q4)) q30 q28) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q33 q34) :) :); (HeckeWeil.Money.refuteLt _ _ q36 :)
   have q38 := HeckeWeil.Money.NormLemma.ticomm q20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q39 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q40 := HeckeWeil.Money.DB.rpPos _ q20 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q20 q20
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q20)))
   have q42 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q41
   have q43 := HeckeWeil.Money.Translate.yes _ _ q42 (Param.r_eq u.base)
   have q44 := HeckeWeil.Money.DB.logPosLe _ _ q40 (HeckeWeil.Money.flipEq _ _ q43)
   have q45 := HeckeWeil.Money.protectCut _ q37 (HeckeWeil.Money.DB.rpLog _ _ _ q38 q39) q44
   have q46 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q14 q23) q45
   let q48 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
   have q52 := fun (q47 : q48 ≤ 0) => have q51 := (fun (q49 : 0 < q4) => have q50 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q4) q49 :); (HeckeWeil.Money.absurdLt _ _ q50 q47 :) :);
     (HeckeWeil.Money.refuteLt _ _ q51 :)
   let q54 := HeckeWeil.Money.scale 1 q48
   let q55 := HeckeWeil.Money.scale 100 q4
   let q57 := Real.log (q3 ^ 100)
   let q58 := Real.log (ParamV.P u)
   let q66 := Real.log q20
   let q74 := HeckeWeil.Money.scale 5000 (Real.log q4) + HeckeWeil.Money.scale 5000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q75 := Real.log q26
   let q76 := HeckeWeil.Money.scale 5000 q75 + (HeckeWeil.Money.scale 5000 q66 + HeckeWeil.Money.scale 5000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q77 := q74 + q76
   let q78 := HeckeWeil.Money.scale 5000 (Real.log q58)
   let q79 := HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78
   have q80 := HeckeWeil.Money.payLeaf 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q80
   have q82 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q81)
   let q83 := HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q79
   let q84 := q83 + q77
   let q85 := HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q79
   have q86 := HeckeWeil.Money.payScale 5000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q84 (q85 + q77) 1 q82
   have q87 := HeckeWeil.Money.payLeaf 5000 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q87
   have q89 := HeckeWeil.Money.payLeft _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q88)
   have q90 := HeckeWeil.Money.payScale 5000 1 q84 (HeckeWeil.Money.scale 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q79 + q77)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q89
   have q92 := HeckeWeil.Money.payLeaf 5000 5000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 q66) _ q92
   have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 q75) _ q93
   have q95 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q94)
   have q97 := HeckeWeil.Money.payLeaf 0 5000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 (Real.log q4)) _ q97
   have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 q75 + (HeckeWeil.Money.scale 0 q66 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q98
   have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
     (HeckeWeil.Money.payLeaf 0 5000 q66)
   have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5000 q75) _ q100
   have q102 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q101)
   have q103 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q83 _ q99) q102
   let q104 := HeckeWeil.Money.scale 5000 (Real.log q4) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q66 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 5000 5000 q75)
   have q106 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q105)
   let q109 := q104 + (HeckeWeil.Money.scale 10000 q75 + (HeckeWeil.Money.scale 0 q66 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have q110 := HeckeWeil.Money.payLeaf 0 346549999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
   have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q110
   have q112 := HeckeWeil.Money.payLeft _ _ _ q109 _ (HeckeWeil.Money.payLeft _ _ _ q79 _ q111)
   let q113 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q79 + q109
   have q114 := HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 6931 q113 (q83 + q109) 1 q112
   have q115 := HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930720000 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q78 _ q115)
   let q117 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999861400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78) + q109
   have q118 := HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 10000 q113 q117 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q109 _ q116)
   have q121 := HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930710000 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q78 _ q121)
   let q123 := HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930710000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78
   let q124 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q123 + q109
   have q125 := HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 10000 q124 q117 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q109 _ q122)
   have q126 := HeckeWeil.Money.payLeaf 0 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
   have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q126
   have q128 := HeckeWeil.Money.payLeft _ _ _ q109 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q127)
   let q129 := HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q123
   have q130 := HeckeWeil.Money.payScale 49999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 6932 q124 (q129 + q109) 1 q128
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q66) _ q92
   have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q75) _ q131
   have q133 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q132)
   have q134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
     (HeckeWeil.Money.payLeaf 0 5000 q66)
   have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q75) _ q134
   have q136 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q135)
   have q138 := HeckeWeil.Money.payRight _ _ _ q129 _ (@HeckeWeil.Money.payLeft 5000 q104 _ q76 _ (@HeckeWeil.Money.payLeft 5000 _ _ _ _ (@HeckeWeil.Money.payLeaf 5000 5000 _)))
   let q140 := q104 + q76
   have q141 := HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 30000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q141)
   let q143 := HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78) + q140
   have q144 := HeckeWeil.Money.payScale 5000 6 q143 (q129 + q140) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q140 _ q142)
   have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeaf 5000 5000 (Real.log q58))
   have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q145
   have q151 := fun (q147 : 0 < q48) => have q150 := (fun (q148 : q4 ≤ 0) => have q149 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q4) q148 :); (HeckeWeil.Money.absurdLe _ _ q149 q147 :) :);
     (HeckeWeil.Money.refuteLe _ _ q150 :)
   have q154 := HeckeWeil.Money.payLeaf 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 40000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 346599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + HeckeWeil.Money.scale 5000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q154)
   have q156 := HeckeWeil.Money.payScale 5000 8 q143 (q85 + q140) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q140 _ q155)
   have q157 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q98)
   have q158 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q165 := fun (q53 : q54 = q55 → q25 = q26 → 0 < q48 → q4 ≤ q25 → 0 < q26) (q56 : q57 = q55 → q54 = q55 → q57 ≤ q58 → 0 < q48 → HeckeWeil.Money.scale 32 q4 ≤ q58)
     (q59 : q57 = q55 → q54 = q55 → q57 ≤ q58 → 0 < q48 → HeckeWeil.Money.scale 64 q4 < q58) (q60 : q58 ≤ HeckeWeil.Money.scale 256 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q61 : q26 ≤ q4) (q62 : q57 ≤ q58) (q63 : q4 ≤ q25)
     (q64 : q25 = q26) (q65 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q66) (q67 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q68 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q69 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q70 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q71 : q54 = q55) (q72 : q57 = q55) => have q91 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q90 (@HeckeWeil.Money.flipEq _ _ q70) :); have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q95 (@HeckeWeil.Money.flipEq _ _ q69) :);
     have q137 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q125 q130 q67) (HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q136 q65) :); have q164 := (fun (q73 : 0 < q48) => have q107 := (HeckeWeil.Money.DB.mulLogP _ _
     (q53 q71 q64 q73 q63) :); have q108 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q106 (HeckeWeil.Money.flipEq _ _ q107) :); have q119 := (HeckeWeil.Money.stepLT _ _ _ q108 (HeckeWeil.Money.payLt _ _ _ _ _ _ q114 q118 q68) :);
     have q120 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q91 q96) q119 :); have q139 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 5000 _ _ q129 q75 (@HeckeWeil.Money.payRight 5000 q76 _ q104 q75
     (@HeckeWeil.Money.payLeft 5000 _ _ _ q75 (HeckeWeil.Money.payLeaf 5000 5000 q75)))) q138 (@HeckeWeil.Money.Bridge.cmpLe _ q26 q75 (@HeckeWeil.Money.Bridge.right q26) _ q4 _ (HeckeWeil.Money.Bridge.right q4)
     (q53 q71 q64 q73 q63) q61) :); have q152 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q4) _ (@HeckeWeil.Money.Bridge.dyadic _ q4 _ (HeckeWeil.Money.Bridge.right q4) 6) _ _ _ (HeckeWeil.Money.Bridge.right q58)
     (HeckeWeil.Money.protectCut _ q151 q73) (q59 q72 q71 q62 q73) :); have q153 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 q138) (HeckeWeil.Money.payLeft _ _ _ q140 _ q146) q152 :);
     have q159 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q4) _ (@HeckeWeil.Money.Bridge.dyadic _ q4 _ (HeckeWeil.Money.Bridge.right q4) 5) _ _ _ (HeckeWeil.Money.Bridge.right q58) (HeckeWeil.Money.protectCut _ q151 q73)
     (q56 q72 q71 q62 q73) :); have q160 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q58) _ (HeckeWeil.Money.scale 256 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.Bridge.dyadic _ _ _ q158 8) q159 q60 :); have q161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q146) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q156 q157) q160 :);
     have q162 := (HeckeWeil.Money.stepLT _ _ _ q139 (HeckeWeil.Money.stepTL _ _ _ q153 q161) :); have q163 := (HeckeWeil.Money.stepTT _ _ _ q120 (HeckeWeil.Money.stepTT _ _ _ q137 q162) :); (HeckeWeil.Money.crash _ q163 :) :);
     (HeckeWeil.Money.refuteLt _ _ q164 :)
   let q171 := HeckeWeil.Money.scale 0 q48
   let q172 := HeckeWeil.Money.scale 100 q26 + HeckeWeil.Money.scale 100 q25
   let q173 := q55 + q171 + q172
   have q174 := HeckeWeil.Money.payScale 1 1 q173 (q55 + q54 + q172) q48 (@HeckeWeil.Money.payLeft 1 _ _ _ q48 (@HeckeWeil.Money.payRight 1 _ q54 q55 q48 (@HeckeWeil.Money.payLeaf 0 1 q48)))
   have q175 := HeckeWeil.Money.payScale 1 100 q173 (HeckeWeil.Money.scale 200 q4 + q171 + q172) q4 (@HeckeWeil.Money.payLeft 100 _ _ q172 q4 (@HeckeWeil.Money.payLeft 100 q55 _ q171 q4 (@HeckeWeil.Money.payLeaf 100 100 q4)))
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q26) _ (HeckeWeil.Money.payLeaf 0 100 q25)
   have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q171) _ q177
   have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q25) _ (HeckeWeil.Money.payLeaf 100 100 q26)
   have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4 + q171) _ q179
   have q182 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q4 + q171 + (HeckeWeil.Money.scale 200 q26 + HeckeWeil.Money.scale 0 q25))
   have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q4) _ (HeckeWeil.Money.payLeaf 0 1 q48)
   have q184 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q26 + HeckeWeil.Money.scale 0 q25) _ q183
   have q190 := fun (q166 : q54 = q55) (q167 : q25 = q26) (q168 : 0 < q48) (q169 : q4 ≤ q25) => have q176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q174 q175 (HeckeWeil.Money.weakenEq _ _ q166) :);
     have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q180 (HeckeWeil.Money.weakenEq _ _ q167) :); have q185 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 q55 _ q54 q4
     (@HeckeWeil.Money.payLeaf 100 100 q4))) (@HeckeWeil.Money.payRight 100 _ q172 _ q25 q177) q169 :); have q189 := (fun (q170 : q26 ≤ 0) => have q186 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q26 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q26 q179) (@HeckeWeil.Money.payZero 100 _) q170) q185 :); have q187 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q182 q184 q168) q186 :);
     have q188 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q176 q181) q187 :); (HeckeWeil.Money.crash _ q188 :) :); (HeckeWeil.Money.refuteLe _ _ q189 :)
   let q196 := HeckeWeil.Money.scale 25 q58
   let q197 := q196 + HeckeWeil.Money.scale 0 q4
   let q198 := HeckeWeil.Money.scale 17 q48
   let q199 := HeckeWeil.Money.scale 25 q57
   let q200 := q198 + q199
   let q201 := q196 + HeckeWeil.Money.scale 2500 q4
   have q202 := HeckeWeil.Money.payScale 25 100 (q197 + q200) (q201 + q200) q4 (@HeckeWeil.Money.payLeft 2500 _ _ _ q4 (@HeckeWeil.Money.payRight 2500 _ _ _ q4 (@HeckeWeil.Money.payLeaf 0 2500 q4)))
   let q204 := HeckeWeil.Money.scale 50 q57
   let q205 := q171 + q204
   let q206 := q197 + q205
   have q207 := HeckeWeil.Money.payScale 17 1 q206 (q197 + (q198 + q204)) q48 (@HeckeWeil.Money.payRight 17 _ _ q197 q48 (@HeckeWeil.Money.payLeft 17 q171 q198 _ q48 (@HeckeWeil.Money.payLeaf 0 17 q48)))
   let q208 := q196 + HeckeWeil.Money.scale 1700 q4
   have q209 := HeckeWeil.Money.payScale 17 100 q206 (q208 + q205) q4 (@HeckeWeil.Money.payLeft 1700 q197 _ q205 q4 (@HeckeWeil.Money.payRight 1700 _ _ q196 q4 (@HeckeWeil.Money.payLeaf 0 1700 q4)))
   let q212 := q171 + q199
   let q213 := q201 + q212
   have q214 := HeckeWeil.Money.payScale 25 32 (q208 + q212) q213 q4 (@HeckeWeil.Money.payLeft 800 q208 q201 _ q4 (@HeckeWeil.Money.payRight 800 _ _ q196 q4 (@HeckeWeil.Money.payLeaf 1700 800 q4)))
   have q216 := HeckeWeil.Money.payLeft _ _ _ q199 _ (HeckeWeil.Money.payLeaf 0 17 q48)
   have q221 := fun (q191 : q57 = q55) (q192 : q54 = q55) (q193 : q57 ≤ q58) (q194 : 0 < q48) => have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q202 (@HeckeWeil.Money.payRight 25 q200 _ q197 q57
     (@HeckeWeil.Money.payRight 25 q199 _ q198 q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) (HeckeWeil.Money.flipEq _ _ q191) :); have q210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q207 q209 (HeckeWeil.Money.weakenEq _ _ q192) :);
     have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 _ q205 q208 q57 (@HeckeWeil.Money.payRight 25 q199 q204 q171 q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) (@HeckeWeil.Money.payLeft 25 q208 _ _ q58
     (@HeckeWeil.Money.payLeft 25 q196 _ _ q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) q193 :); have q217 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 q213) (HeckeWeil.Money.payRight _ _ _ q201 _ q216) q194 :);
     have q220 := (fun (q195 : q58 < HeckeWeil.Money.scale 32 q4) => have q215 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q208 _ _ q58 (@HeckeWeil.Money.payLeft 25 q196 _ _ q58
     (@HeckeWeil.Money.payLeaf 25 25 q58))) q214 q195 :); have q218 := (HeckeWeil.Money.stepLT _ _ _ q211 (HeckeWeil.Money.stepTT _ _ _ q215 q217) :); have q219 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q203 q210) q218 :); (HeckeWeil.Money.crash _ q219 :) :); (HeckeWeil.Money.refuteLt _ _ q220 :)
   let q227 := HeckeWeil.Money.scale 9 q48
   let q228 := q227 + q199
   have q229 := HeckeWeil.Money.payScale 25 100 (q197 + q228) (q201 + q228) q4 (@HeckeWeil.Money.payLeft 2500 q197 q201 _ q4 (@HeckeWeil.Money.payRight 2500 _ _ q196 q4 (@HeckeWeil.Money.payLeaf 0 2500 q4)))
   have q231 := HeckeWeil.Money.payScale 9 1 q206 (q197 + (q227 + q204)) q48 (@HeckeWeil.Money.payRight 9 q205 _ q197 q48 (@HeckeWeil.Money.payLeft 9 q171 q227 q204 q48 (@HeckeWeil.Money.payLeaf 0 9 q48)))
   let q232 := q196 + HeckeWeil.Money.scale 900 q4
   have q233 := HeckeWeil.Money.payScale 9 100 q206 (q232 + q205) q4 (@HeckeWeil.Money.payLeft 900 q197 _ q205 q4 (@HeckeWeil.Money.payRight 900 _ _ q196 q4 (@HeckeWeil.Money.payLeaf 0 900 q4)))
   have q235 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payLeaf 25 25 q57)
   have q237 := HeckeWeil.Money.payRight _ _ _ q196 _ (HeckeWeil.Money.payLeaf 900 1600 q4)
   have q238 := HeckeWeil.Money.payScale 25 64 (q232 + q212) q213 q4 (HeckeWeil.Money.payLeft _ _ _ q212 _ q237)
   have q240 := HeckeWeil.Money.payLeft _ _ _ q199 _ (HeckeWeil.Money.payLeaf 0 9 q48)
   have q245 := fun (q222 : q57 = q55) (q223 : q54 = q55) (q224 : q57 ≤ q58) (q225 : 0 < q48) => have q230 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 (@HeckeWeil.Money.payRight 25 q228 _ q197 q57
     (@HeckeWeil.Money.payRight 25 q199 q204 q227 q57 (@HeckeWeil.Money.payLeaf 25 25 q57))) (HeckeWeil.Money.flipEq _ _ q222) :); have q234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q231 q233 (HeckeWeil.Money.weakenEq _ _ q223) :);
     have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q232 _ q235) (@HeckeWeil.Money.payLeft 25 q232 _ q212 q58 (@HeckeWeil.Money.payLeft 25 q196 _ _ q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) q224 :);
     have q241 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 q213) (HeckeWeil.Money.payRight _ _ _ q201 _ q240) q225 :); have q244 := (fun (q226 : q58 ≤ HeckeWeil.Money.scale 64 q4) =>
     have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q232 _ q212 q58 (@HeckeWeil.Money.payLeft 25 q196 _ _ q58 (@HeckeWeil.Money.payLeaf 25 25 q58))) q238 q226 :); have q242 := (HeckeWeil.Money.stepLT _ _ _ q236
     (HeckeWeil.Money.stepLT _ _ _ q239 q241) :); have q243 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q230 q234) q242 :); (HeckeWeil.Money.crash _ q243 :) :); (HeckeWeil.Money.refuteLe _ _ q244 :)
   let q247 := Real.log (ParamV.P u)⁻¹
   let q252 := Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999 * q2)
   let q253 := Real.log q2
   let q255 := Real.log ((ParamV.P u)⁻¹ * q2)
   let q261 := HeckeWeil.Money.scale 20480000 q253
   let q262 := HeckeWeil.Money.scale 20480000 q255
   have q263 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payLeaf 0 20480000 q247)
   have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)))) _ (HeckeWeil.Money.payRight _ _ _ q261 _ q263)
   let q265 := HeckeWeil.Money.scale 20480000 q252
   let q266 := HeckeWeil.Money.scale 20480000 (Real.log 1) + (q265 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999)))
   let q267 := HeckeWeil.Money.scale 8845836491196 1 + (HeckeWeil.Money.scale 20480000 q58 + HeckeWeil.Money.scale 12766114910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q266
   have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12766114910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q58)
   have q269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8845836491196 1) _ q268
   let q270 := HeckeWeil.Money.scale 0 q247 + q262
   let q271 := q261 + q270
   let q272 := q271 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   have q273 := HeckeWeil.Money.payLeft _ _ _ q272 _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q269)
   let q275 := q271 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   let q276 := HeckeWeil.Money.scale 0 q58
   let q277 := HeckeWeil.Money.scale 8845836491196 1 + (q276 + HeckeWeil.Money.scale 12766114910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q278 := HeckeWeil.Money.payLeft _ _ _ (q265 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999))) _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
   have q279 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payRight _ _ _ q277 _ q278)
   have q280 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0))
   have q281 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))) _ q280
   have q282 := HeckeWeil.Money.payRight _ _ _ (q277 + q266) _ (HeckeWeil.Money.payRight _ _ _ q271 _ q281)
   have q283 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q279 (HeckeWeil.Money.payNeg _ _ _ _ q282)
   have q284 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999))
   have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q265 _ q284)
   have q286 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payRight _ _ _ q277 _ q285)
   have q288 := HeckeWeil.Money.payLeaf 512000000 512000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))) _ q288
   have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0))) _ q289
   let q291 := q265 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999))
   let q292 := HeckeWeil.Money.scale 0 (Real.log 1) + q291
   let q293 := q277 + q292
   have q294 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q290)
   let q295 := q271 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   let q296 := q293 + q295
   have q297 := HeckeWeil.Money.payScale 20480000 25 (q293 + q272) q296 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q294
   have q298 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))
   have q299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q298
   have q300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0))) _ q299
   have q301 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q271 _ q300)
   have q303 := HeckeWeil.Money.payLeaf 12766114910000 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8845836491196 1) _ (HeckeWeil.Money.payRight _ _ _ q276 _ q303)
   have q305 := HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q304)
   let q306 := q276 + HeckeWeil.Money.scale 12767138910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q307 := HeckeWeil.Money.scale 8845836491196 1 + q306
   have q308 := HeckeWeil.Money.payScale 20480000 50 q296 (q307 + q292 + q295) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q305
   have q309 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q308 (@HeckeWeil.Money.payLeft 20480000 _ _ q295 _ (@HeckeWeil.Money.payRight 20480000 q292 _ q307 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q291 _ (HeckeWeil.Money.payLeaf 0 20480000
     (Real.log 1)))))
   have q311 := HeckeWeil.Money.payLeft _ _ _ q270 _ (HeckeWeil.Money.payLeaf 0 20480000 q253)
   have q312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)))) _ q311
   have q313 := HeckeWeil.Money.payRight _ _ _ (q307 + (HeckeWeil.Money.scale 20480000 (Real.log 1) + q291)) _ q312
   have q314 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ (@HeckeWeil.Money.payRight 20480000 q266 _ q307 _ (@HeckeWeil.Money.payRight 20480000 _ q291 _ _
     (HeckeWeil.Money.payRight _ _ _ q265 _ q284)))) q313
   have q315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q252)
   have q316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q315
   let q317 := HeckeWeil.Money.scale 0 q253 + q270 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   have q318 := HeckeWeil.Money.payLeft _ _ _ q317 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q316)
   have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q247) _ (HeckeWeil.Money.payLeaf 0 20480000 q255)
   have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q253) _ q322
   have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)))) _ q323
   let q325 := HeckeWeil.Money.scale 20480000 (Real.log 1) + (HeckeWeil.Money.scale 40960000 q252 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999)))
   let q326 := q307 + q325
   have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q255) _ (HeckeWeil.Money.payLeaf 0 20480000 q247)
   have q328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q253) _ q327
   have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)))) _ q328
   have q330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q326 _ q329) (@HeckeWeil.Money.payRight 20480000 _ _ q326 q253 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q253
     (@HeckeWeil.Money.payLeft 20480000 _ q261 _ q253 (HeckeWeil.Money.payLeaf 0 20480000 q253))))
   let q332 := q261 + (HeckeWeil.Money.scale 20480000 q247 + HeckeWeil.Money.scale 0 q255) + (HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   have q333 := HeckeWeil.Money.payLeft _ _ _ q332 _ (@HeckeWeil.Money.payLeft 8845836491196 _ q307 q325 _ (@HeckeWeil.Money.payLeft 8845836491196 _ _ q306 _ (@HeckeWeil.Money.payLeaf 0 8845836491196 _)))
   let q334 := HeckeWeil.Money.scale 0 1 + q306 + q325 + q332
   have q335 := HeckeWeil.Money.payScale 1276271316 6931 q334 (q326 + q332) 1 q333
   have q336 := HeckeWeil.Money.payLeaf 12767138910000 12762713160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q276 _ q336)
   have q338 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q337)
   let q339 := HeckeWeil.Money.scale 0 1 + (q276 + HeckeWeil.Money.scale 25529852070000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q325 + q332
   have q340 := HeckeWeil.Money.payScale 1276271316 10000 q334 q339 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q338
   have q341 := HeckeWeil.Money.payLeaf 12768980040000 12760872030000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q276 _ q341)
   have q343 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q342)
   let q344 := q276 + HeckeWeil.Money.scale 12768980040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q345 := HeckeWeil.Money.scale 0 1 + q344 + q325 + q332
   have q346 := HeckeWeil.Money.payScale 1276087203 10000 q345 q339 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q343
   have q347 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payLeaf 0 8845836491196 1)
   have q348 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q325 _ q347)
   let q349 := HeckeWeil.Money.scale 8845836491196 1 + q344
   have q350 := HeckeWeil.Money.payScale 1276087203 6932 q345 (q349 + q325 + q332) 1 q348
   let q352 := q349 + q266
   have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q247) _ (HeckeWeil.Money.payLeaf 0 20480000 q255)
   have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)))) _ (HeckeWeil.Money.payRight _ _ _ q261 _ q353)
   have q356 := HeckeWeil.Money.payLeaf 12763737160000 5242880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8845836491196 1) _ (HeckeWeil.Money.payRight _ _ _ q276 _ q356)
   let q358 := q261 + (HeckeWeil.Money.scale 20480000 q247 + q262)
   let q359 := q358 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 1024000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   have q360 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q357)
   have q361 := HeckeWeil.Money.payScale 20480000 256 (HeckeWeil.Money.scale 8845836491196 1 + (q276 + HeckeWeil.Money.scale 12763737160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q266 + q359) (q352 + q359) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q360
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12763737160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q58)
   have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8845836491196 1) _ q362
   have q364 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q363)
   have q365 := HeckeWeil.Money.payLeaf 12763737160000 2377750000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q58) _ q365
   have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8845836491196 1) _ q366
   let q368 := q358 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 512000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0))))
   have q369 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payLeft _ _ _ q266 _ q367)
   let q370 := HeckeWeil.Money.scale 8845836491196 1 + (HeckeWeil.Money.scale 20480000 q58 + HeckeWeil.Money.scale 12763737160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q266
   let q371 := q370 + q368
   have q372 := HeckeWeil.Money.payScale 125000 19022 q371 (q267 + q368) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q369
   have q378 := fun (q246 : q247 = -q58) (q248 : Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999) = Real.log 1 + -Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0)) (q249 : Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 25 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0)) (q250 : Real.log (HeckeWeil.Money.NormLemma.qp 1125899906842623 0) = HeckeWeil.Money.scale 50 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q251 : q252 = Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999) + q253) (q254 : q255 = q247 + q253)
     (q256 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q257 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q258 : q252 < q255) (q259 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q274 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q267 _ q264) (HeckeWeil.Money.payNeg _ _ _ _ q273) (HeckeWeil.Money.weakenEq _ _ q246) :); have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q283 q286 (@HeckeWeil.Money.flipEq _ _ q248) :);
     have q302 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 q272 q275 _ _ (HeckeWeil.Money.payRight _ _ _ q271 _ q281)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q297 q301) (@HeckeWeil.Money.weakenEq _ _ q249) :);
     have q310 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q301 q309 (@HeckeWeil.Money.weakenEq _ _ q250) :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q318 (@HeckeWeil.Money.flipEq q252 _ q251) :);
     have q320 := (HeckeWeil.Money.stepLL _ _ _ q302 (HeckeWeil.Money.stepLL _ _ _ q310 q319) :); have q321 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q274 q287) q320 :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q326 _ q324) q330 (@HeckeWeil.Money.weakenEq q255 _ q254) :); have q351 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q335 q340 q256)
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q346 q350 q257) :); have q355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ q332 q252 (@HeckeWeil.Money.payRight 20480000 q266 q325 q349 q252 q316))
     (HeckeWeil.Money.payRight _ _ _ q352 _ q354) q258 :); have q373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 125000 4096 _ _ _ (@HeckeWeil.Money.payRight 512000000 _ q359 _ _
     (@HeckeWeil.Money.payRight 512000000 _ _ q358 _ q290))) q372 q259 :); have q377 := (fun (q260 : HeckeWeil.Money.scale 256 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q58) => have q374 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q361 q364 q260) q373 :); have q375 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q331 q351) (HeckeWeil.Money.stepTT _ _ _ q355 q374) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q321 q375) :) :); (HeckeWeil.Money.refuteLt _ _ q377 :)
   have q379 := HeckeWeil.Money.LogConst.ratLog 0 99999999999999999999999999999999999999999999999999
   have q380 := HeckeWeil.Money.LogConst.splitLog 99999999999999999999999999999999999999999999999999 24 25 1125899906842623 rfl
   have q381 := HeckeWeil.Money.LogConst.splitLog 1125899906842623 1 50 0 rfl
   have q382 := HeckeWeil.Money.Translate.rdiv q2 (OfScientific.ofScientific 1 false 50)
   have q383 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 50) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 49)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 49) (@HeckeWeil.Money.NormLemma.qp_pow 9 0 50 99999999999999999999999999999999999999999999999999 0 rfl)))
   have q384 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q383
   have q385 := HeckeWeil.Money.NormLemma.tr _ _ _ q384 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q386 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 50) q385
   have q387 := HeckeWeil.Money.NormLemma.qp_inv 99999999999999999999999999999999999999999999999999 0
   have q388 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q386) q387
   have q389 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q388
   have q390 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (@HeckeWeil.Money.NormLemma.ticomm q2 _)
   have q391 := HeckeWeil.Money.NormLemma.ticomm q2 ((ParamV.P u)⁻¹)
   have q392 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 (ParamV.P u)) q391
   have q393 := HeckeWeil.Money.Translate.r_le _ _ _ _ q392 (HeckeWeil.Money.NormLemma.tr _ _ _ q382 q390)
   have q396 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q398 := HeckeWeil.Money.stepTL _ _ _ q40 (HeckeWeil.Money.flipEq _ _ q43)
   have q399 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q3 99))
   have q400 := HeckeWeil.Money.Translate.r_le _ _ _ _ q399 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q401 := HeckeWeil.Money.Translate.yes _ _ q400 (@And.left _ _ (@ParamV.P_bounds u))
   have q402 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q398) q401
   have q403 := HeckeWeil.Money.DB.logPosLe _ _ q398 (HeckeWeil.Money.weakenEq _ _ q43)
   have q404 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q407 := fun (q1 : ¬q2 / ParamV.P u ≤ q2 / OfScientific.ofScientific 1 false 50) => have q394 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q393 q1) :); have q395 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.DB.Same.pos q2 _ (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999 q2) (@scale_pos _)) (HeckeWeil.Money.relax _ _ q394) :); have q397 := (HeckeWeil.Money.protectCut _ q378
     (Real.log_inv (ParamV.P u)) q379 q380 q381 (@HeckeWeil.Money.DB.mulLogP _ q2 (@HeckeWeil.Money.DB.Same.pos q2 _ (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999 q2) (@scale_pos _)))
     (HeckeWeil.Money.DB.mulLogP _ _ q395) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper (@HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos q2 _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999 q2) (@scale_pos _)) q394) q396 :); have q405 := (HeckeWeil.Money.protectCut _ q165 (HeckeWeil.Money.protectCut _ q190)
     (HeckeWeil.Money.protectCut _ q221) (HeckeWeil.Money.protectCut _ q245) q397 q45 q402 q403 (HeckeWeil.Money.DB.rpLog _ _ _ q38 q39) (@HeckeWeil.Money.DB.logPosLe _ q20
     (@Real.exp_pos _) q22) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower (@Real.log_exp _) q404 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.powLog q3 100) :);
     (HeckeWeil.Money.badPair _ _ q46 (HeckeWeil.Money.protectCut _ q52 q405) :)
   exact Classical.byContradiction q407)

/-- Although the marker charge on the slot only approximates the ideal leaf charge
(after scale and cash adjustments), its pairing with the signal vanishes exactly:
they live on disjoint blocks. -/
lemma signal_fee : (∑ v, v.weight * pair (x.scene.dose.Q v) x.signal) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have marker : x.T.block.On x.l.mark.bits (x.scene.marker v) :=
    x.T.ch_on (x.scene.S.meter.ch_f u.base (x.scene.balanced v) (x.scene.l.mark.dep.map _))
  have on : x.T.block.On x.l.mark.bits (x.scene.dose.Q v) :=
    ((marker.dil _).shift _).round _
  refine mul_eq_zero_of_right _ ?_
  refine (x.T.block.pair_eq (Finset.disjoint_coe.mpr x.l.disj.symm) on
    (x.T.ch_on (ch_signalV x.site x.l))).trans ?_
  exact mul_eq_zero_of_right _ x.len_signal

lemma event_fixed (i : Step n k) (b : Bool) (w) :
    x.scene.dose.Fixed ((x.event i b).gate w) := by
  apply x.scene.fixed
  exact x.l.mark_shift _

end LeafV
end Assembly
end OAI.NumberTheory.ShaFiniteness
