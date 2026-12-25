-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Screen
public import OAI.NumberTheory.ShaAV.SF.Activation.Show
public import OAI.NumberTheory.ShaAV.SF.Activation.Dawn
public import OAI.NumberTheory.ShaFiniteness.FS.Charged
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit

/- Modified from ShaFiniteness.Activation.Day; see also credits in ShaFiniteness. -/

/-!
# The charged Eye
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV
open OAI.NumberTheory.RankCircuits EC

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma honors {T : d.script.Bop} (ht : T.Rat) (hs : T.Safe c.l.safe) (z) :
    c.S.Honors c.dose.hist z T := by
  intro m hm σ _
  have h : c.dose.hist.On (c.S.tape.Stable (T σ)) := by
    refine (c.S.on_charges ..).mpr fun v i => ?_
    refine c.stable_of_act (ht σ) (hs σ) (fun g hg => ?_) _
    rw [Meter.act, c.S.action]
    exact c.fixed hg v
  exact h m hm

omit [TapeTheory] [FlagTheory] in
/-- Sufficiency of precision for the charged screen, and for shifting
through the p-window across a vertical charge gap. -/
lemma lo_large (q : ℚ) {a : ℝ} (ha : 8 * scale q * u.P ≤ a) :
    u.P ≤ (actSlot q).lo d.arena.p a := by
  rw [(actSlot q).lo_pos _ (show 0 ≤ a by (set_option backward.isDefEq.respectTransparency false in
                                           have qq2 := HeckeWeil.Money.DB.scaleSame 7 0 (ParamV.P u * scale q)
                                           have qq3 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                           have qq4 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                             (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                           have qq5 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq4 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                           have qq6 := HeckeWeil.Money.Translate.yes _ _ qq5 (@And.left _ _ (@ParamV.P_bounds u))
                                           have qq7 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.stepLL _ _ _ qq3 qq6) (HeckeWeil.Money.relax _ _ (scale_pos q))
                                           have qq8 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr (scale q))
                                           have qq9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq8 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                           have qq10 := HeckeWeil.Money.NormLemma.tr _ _ _ qq9 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ _)))
                                           have qq11 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq10 (HeckeWeil.Money.NormLemma.rr a)
                                           have qq12 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.Same.nn qq2 qq7) (HeckeWeil.Money.Translate.yes _ _ qq11 ha)
                                           have qq14 := fun (qq1 : ¬0 ≤ a) => HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.refuteLe _ _ qq1) qq12
                                           exact Classical.byContradiction qq14)),
    le_sub_iff_add_le, le_div_iff₀ (actSlot q).pos']
  have he : (actSlot q).err d.arena.p = Real.log d.arena.p.val := by
    rw [OAI.NumberTheory.RankCircuits.Square.Stamp.err, actSlot_t, actSlot_a,
      mul_div_cancel_left₀ _ (scale_pos _).ne']
  rw [he]
  apply le_trans (mul_le_mul (add_le_add le_rfl d.arena.p_small) (actSlot q).b_le
    (actSlot q).pos'.le (show 0 ≤ u.P + 2 * u.P by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have qq3 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                    have qq4 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq3
                                                    have qq5 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq4
                                                    have qq7 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                                    have qq8 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                      (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                      (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                    have qq9 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq8 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                    have qq10 := HeckeWeil.Money.Translate.yes _ _ qq9 (@And.left _ _ (@ParamV.P_bounds u))
                                                    have qq11 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)) (HeckeWeil.Money.stepLL _ _ _ qq7 qq10)
                                                    have qq12 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.stepLL _ _ _ qq7 qq10) qq11
                                                    have qq13 := fun (qq1 : ¬0 ≤ ParamV.P u + 2 * ParamV.P u) => have qq6 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq5 qq1) :);
                                                      (HeckeWeil.Money.badPair _ _ qq6 qq12 :)
                                                    exact Classical.byContradiction qq13)))
  rw [actSlot_a]
  exact le_trans (by (set_option backward.isDefEq.respectTransparency false in
                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let qq3 := scale q
                      have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                      let qq5 := qq3 * ParamV.P u
                      let qq6 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0 * qq5))
                      let qq7 := HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u
                      let qq8 := Real.log qq7
                      let qq9 := ParamV.P u + qq7
                      let qq10 := qq3 * qq9
                      let qq11 := HeckeWeil.Money.scale 1 (Real.log qq10)
                      let qq12 := Real.log qq9
                      let qq13 := HeckeWeil.Money.scale 1 qq12
                      let qq14 := HeckeWeil.Money.NormLemma.qp 1 0 * qq10
                      let qq15 := Real.log qq14
                      let qq16 := qq11 + (qq13 + HeckeWeil.Money.scale 1 qq15)
                      let qq17 := qq6 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 qq8) + qq16
                      let qq18 := HeckeWeil.Money.scale 1 (Real.log (ParamV.P u))
                      let qq19 := HeckeWeil.Money.scale 1 (Real.log qq5)
                      have qq20 := HeckeWeil.Money.payLeft _ _ _ (qq19 + HeckeWeil.Money.scale 1 (Real.log qq3)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                      have qq21 := HeckeWeil.Money.payRight _ _ _ (qq18 + HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq20
                      have qq22 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq21) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                      have qq23 := HeckeWeil.Money.payLeaf 0 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      let qq24 := HeckeWeil.Money.scale 1 (Real.log 1) + (qq19 + HeckeWeil.Money.scale 1 (Real.log qq3))
                      have qq25 := HeckeWeil.Money.payLeft _ _ _ qq24 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq23)
                      let qq26 := qq18 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq24
                      let qq27 := qq18 + HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq24
                      have qq28 := HeckeWeil.Money.payScale 1 3 (qq26 + qq17) (qq27 + qq17) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq25)
                      have qq29 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq28 (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq21)
                      have qq30 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
                      have qq31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq8) _ qq30
                      have qq32 := HeckeWeil.Money.payLeft _ _ _ qq16 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq31)
                      have qq33 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq29 (HeckeWeil.Money.payRight _ _ _ qq26 _ qq32) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
                      let qq34 := qq6 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 qq8)
                      have qq35 := HeckeWeil.Money.payRight _ _ _ qq34 _ (@HeckeWeil.Money.payRight 1 _ _ qq11 qq15 (@HeckeWeil.Money.payRight 1 _ _ qq13 qq15 (@HeckeWeil.Money.payLeaf 0 1 qq15)))
                      let qq36 := HeckeWeil.Money.scale 0 qq15
                      let qq37 := qq34 + (qq11 + (qq13 + qq36))
                      have qq38 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq39 := HeckeWeil.Money.payLeft _ _ _ qq24 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq38)
                      let qq40 := qq18 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq41 := HeckeWeil.Money.payLeft _ _ _ (qq13 + qq36) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log qq10))
                      have qq42 := HeckeWeil.Money.payRight _ _ _ (qq40 + qq24) _ (HeckeWeil.Money.payRight _ _ _ qq34 _ qq41)
                      have qq43 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq39) qq42
                      have qq44 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                      have qq45 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                      have qq46 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq45 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have qq47 := HeckeWeil.Money.Translate.yes _ _ qq46 (@And.left _ _ (@ParamV.P_bounds u))
                      have qq48 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos q)) (HeckeWeil.Money.stepLL _ _ _ qq44 qq47)
                      have qq49 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 7 0 qq5) qq48
                      have qq50 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have qq51 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq50
                      have qq52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq3)
                      have qq53 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq51 qq52
                      have qq54 := HeckeWeil.Money.NormLemma.tr _ _ _ qq53 (@HeckeWeil.Money.NormLemma.tr _ _ qq14 (@HeckeWeil.Money.NormLemma.ticomm qq9 _) (@HeckeWeil.Money.NormLemma.tiass _ qq3 qq9))
                      have qq55 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr qq3)
                      have qq56 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq55 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have qq57 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 7 0) qq3 (ParamV.P u)
                      have qq58 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq54 (HeckeWeil.Money.NormLemma.tr _ _ _ qq56 qq57)
                      have qq62 := HeckeWeil.Money.payRight _ _ _ qq19 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log qq3))
                      have qq63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq62
                      have qq64 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq63)
                      have qq65 := HeckeWeil.Money.payRight _ _ _ qq34 _ (@HeckeWeil.Money.payRight 1 _ _ qq11 qq12 (@HeckeWeil.Money.payLeft 1 qq13 _ qq36 qq12 (@HeckeWeil.Money.payLeaf 1 1 qq12)))
                      have qq66 := HeckeWeil.Money.payRight _ _ _ (qq40 + (HeckeWeil.Money.scale 1 (Real.log 1) + (qq19 + HeckeWeil.Money.scale 2 (Real.log qq3)))) _ qq65
                      have qq71 := fun (qq67 : 0 < qq14) => have qq70 := (fun (qq68 : qq10 ≤ 0) => have qq69 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 qq10) qq68 :); (HeckeWeil.Money.absurdLe _ _ qq69 qq67 :) :);
                        (HeckeWeil.Money.refuteLe _ _ qq70 :)
                      let qq76 := qq11 + (HeckeWeil.Money.scale 2 qq12 + qq36)
                      let qq77 := qq34 + qq76
                      have qq78 := HeckeWeil.Money.payLeaf 0 1 (Real.log (ParamV.P u))
                      have qq79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq78
                      have qq80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1) + (qq19 + HeckeWeil.Money.scale 2 (Real.log qq3))) _ qq79
                      have qq81 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 qq24 _ _ _ qq63)) (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq80)
                      let qq82 := HeckeWeil.Money.scale 0 (Real.log (ParamV.P u)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log qq3)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log qq5))
                      have qq84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq83
                      have qq85 := HeckeWeil.Money.payLeft _ _ _ qq77 _ (HeckeWeil.Money.payRight _ _ _ qq82 _ qq84)
                      let qq87 := HeckeWeil.Money.scale 1 qq7
                      let qq91 := HeckeWeil.Money.scale 1 qq9
                      have qq92 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 3 (ParamV.P u) + (HeckeWeil.Money.scale 0 qq7 + qq91)) (HeckeWeil.Money.scale 3 (ParamV.P u) + (qq87 + qq91)) qq7 (@HeckeWeil.Money.payRight 1 _ _ _ qq7
                        (@HeckeWeil.Money.payLeft 1 _ qq87 _ qq7 (@HeckeWeil.Money.payLeaf 0 1 qq7)))
                      have qq94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq7 + HeckeWeil.Money.scale 0 qq9) _ (HeckeWeil.Money.payLeaf 5 1 (ParamV.P u))
                      have qq95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq9) _ (HeckeWeil.Money.payLeaf 0 1 qq7)
                      have qq96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (ParamV.P u)) _ qq95
                      have qq98 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 6 (ParamV.P u) + (qq87 + HeckeWeil.Money.scale 0 qq9))
                      have qq99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (ParamV.P u)) _ (@HeckeWeil.Money.payRight 1 _ qq91 qq87 qq9 (@HeckeWeil.Money.payLeaf 0 1 qq9))
                      have qq103 := fun (qq86 : qq87 = HeckeWeil.Money.scale 2 (ParamV.P u)) (qq88 : qq9 = qq9) (qq89 : 0 < qq9) => have qq93 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 (@HeckeWeil.Money.payScale 1 2 _ _ _
                        (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 3 2 _))) (HeckeWeil.Money.weakenEq _ _ qq86) :); have qq97 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ qq9
                        (@HeckeWeil.Money.payRight 1 _ qq91 _ qq9 (@HeckeWeil.Money.payLeaf 0 1 qq9))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq94 qq96) (HeckeWeil.Money.weakenEq _ _ qq88) :); have qq102 := (fun (qq90 : ParamV.P u ≤ 0) =>
                        have qq100 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ qq98 qq99 qq89) (@HeckeWeil.Money.payLe 3 _ _ _ _ _ (@HeckeWeil.Money.payLeft 3 _ _ _ _ (@HeckeWeil.Money.payLeaf 3 3 _))
                        (@HeckeWeil.Money.payZero 3 _) qq90) :); have qq101 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq93 qq97) qq100 :); (HeckeWeil.Money.crash _ qq101 :) :); (HeckeWeil.Money.refuteLe _ _ qq102 :)
                      have qq109 := fun (qq104 : 0 < qq10) (qq105 : 0 ≤ qq3) => have qq108 := (fun (qq106 : qq9 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq105 qq106) qq104 :); (HeckeWeil.Money.refuteLe _ _ qq108 :)
                      have qq114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ (HeckeWeil.Money.payLeaf 0 1 qq8)
                      have qq115 := HeckeWeil.Money.payLeft _ _ _ qq76 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq114)
                      have qq116 := HeckeWeil.Money.payRight _ _ _ (qq82 + (HeckeWeil.Money.scale 1 (Real.log 1) + (HeckeWeil.Money.scale 2 (Real.log qq5) + HeckeWeil.Money.scale 1 (Real.log qq3)))) _ qq115
                      let qq117 := qq6 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 qq8) + qq76
                      have qq118 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (ParamV.P u))) _ qq118
                      have qq120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1) + (HeckeWeil.Money.scale 2 (Real.log qq5) + HeckeWeil.Money.scale 1 (Real.log qq3))) _ qq119
                      have qq121 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq120) (@HeckeWeil.Money.payLeft 1 _ _ qq117 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ qq18 _ _ qq78)))
                      let qq125 := qq18 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      let qq126 := qq125 + qq24
                      have qq127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq8) _ qq30
                      have qq128 := HeckeWeil.Money.payLeft _ _ _ qq76 _ (HeckeWeil.Money.payRight _ _ _ qq6 _ qq127)
                      have qq129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq126 _ qq128) (@HeckeWeil.Money.payLeft 1 qq126 _ qq117 _ (@HeckeWeil.Money.payRight 1 qq24 _ qq125 _ qq84))
                      have qq130 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0 * qq5))
                      have qq131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 qq8) _ qq130
                      have qq132 := HeckeWeil.Money.payRight _ _ _ qq126 _ (HeckeWeil.Money.payLeft _ _ _ qq76 _ qq131)
                      let qq134 := qq6 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 qq8)
                      have qq135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq12) _ (HeckeWeil.Money.payLeaf 0 1 qq15)
                      have qq136 := HeckeWeil.Money.payRight _ _ _ qq134 _ (HeckeWeil.Money.payRight _ _ _ qq11 _ qq135)
                      have qq138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq15) _ (HeckeWeil.Money.payLeaf 1 1 qq12)
                      have qq139 := HeckeWeil.Money.payRight _ _ _ qq134 _ (HeckeWeil.Money.payRight _ _ _ qq11 _ qq138)
                      let qq140 := qq134 + qq16
                      have qq141 := HeckeWeil.Money.payLeft _ _ _ qq140 _ (@HeckeWeil.Money.payLeft 1 qq125 _ qq24 _ (@HeckeWeil.Money.payRight 1 _ _ qq18 _ (@HeckeWeil.Money.payLeaf 2 1 _)))
                      have qq142 := HeckeWeil.Money.payScale 1 1 (qq126 + qq140) (qq27 + qq140) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq141
                      have qq143 := HeckeWeil.Money.payRight _ _ _ qq27 _ (@HeckeWeil.Money.payLeft 1 qq134 _ qq16 qq8 (@HeckeWeil.Money.payRight 1 _ _ qq6 qq8 (@HeckeWeil.Money.payRight 1 _ _ _ qq8 (HeckeWeil.Money.payLeaf 0 1 qq8))))
                      have qq144 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq7) 1
                      let qq149 := HeckeWeil.Money.scale 4 qq9
                      have qq150 := HeckeWeil.Money.payScale 2 1 (HeckeWeil.Money.scale 0 (ParamV.P u) + (HeckeWeil.Money.scale 6 qq7 + qq149)) (HeckeWeil.Money.scale 0 (ParamV.P u) + (HeckeWeil.Money.scale 8 qq7 + qq149)) qq7
                        (@HeckeWeil.Money.payRight 2 _ _ _ qq7 (@HeckeWeil.Money.payLeft 2 _ _ _ qq7 (@HeckeWeil.Money.payLeaf 6 2 qq7)))
                      have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8 qq7 + HeckeWeil.Money.scale 0 qq9) _ (HeckeWeil.Money.payLeaf 0 4 (ParamV.P u))
                      have qq153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq9) _ (HeckeWeil.Money.payLeaf 8 4 qq7)
                      have qq154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (ParamV.P u)) _ qq153
                      have qq156 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 4 (ParamV.P u) + (HeckeWeil.Money.scale 12 qq7 + HeckeWeil.Money.scale 0 qq9))
                      have qq157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12 qq7) _ (HeckeWeil.Money.payLeaf 0 1 qq9)
                      have qq158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (ParamV.P u)) _ qq157
                      have qq160 := HeckeWeil.Money.payScale 3 2 (HeckeWeil.Money.scale 4 (ParamV.P u) + (HeckeWeil.Money.scale 6 qq7 + qq91)) (HeckeWeil.Money.scale 4 (ParamV.P u) + (HeckeWeil.Money.scale 12 qq7 + qq91)) qq7
                        (@HeckeWeil.Money.payRight 6 _ _ _ qq7 (@HeckeWeil.Money.payLeft 6 _ _ qq91 qq7 (@HeckeWeil.Money.payLeaf 6 6 qq7)))
                      have qq164 := fun (qq145 : qq87 = HeckeWeil.Money.scale 2 (ParamV.P u)) (qq146 : qq9 = qq9) (qq147 : 0 < qq9) => have qq151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2 2 _ _ _
                        (@HeckeWeil.Money.payLeft 4 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 4 _))) qq150 (HeckeWeil.Money.flipEq _ _ qq145) :); have qq155 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ _ qq9
                        (@HeckeWeil.Money.payRight 4 _ qq149 _ qq9 (@HeckeWeil.Money.payLeaf 0 4 qq9))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq152 qq154) (HeckeWeil.Money.weakenEq _ _ qq146) :);
                        have qq159 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq156 qq158 qq147 :); have qq163 := (fun (qq148 : HeckeWeil.Money.scale 2 qq7 < qq9) => have qq161 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq160
                        (@HeckeWeil.Money.payRight 3 _ _ _ qq9 (@HeckeWeil.Money.payRight 3 qq91 qq149 _ qq9 (@HeckeWeil.Money.payLeaf 1 3 qq9))) qq148 :); have qq162 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ qq151 qq155) (HeckeWeil.Money.stepTT _ _ _ qq159 qq161) :); (HeckeWeil.Money.crash _ qq162 :) :); (HeckeWeil.Money.refuteLt _ _ qq163 :)
                      have qq171 := fun (qq1 : ¬(ParamV.P u + 2 * ParamV.P u) * (2 * qq3) ≤ 8 * qq3 * ParamV.P u) => have qq59 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq58 qq1) :);
                        have qq60 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ qq49 qq59) :); have qq61 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq26 _ qq35) qq43
                        (HeckeWeil.Money.weakenEq _ _ qq60) :); have qq72 := (HeckeWeil.Money.protectCut _ qq71 (HeckeWeil.Money.stepLT _ _ _ qq49 qq59) :); have qq73 := (HeckeWeil.Money.weakenEq _ _
                        (HeckeWeil.Money.DB.mulLogP _ _ qq72) :); have qq74 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq42 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq64 qq66) qq73 :); have qq75 := (HeckeWeil.Money.stepLL _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ qq22 qq33) (HeckeWeil.Money.stepLL _ _ _ qq61 qq74) :); have qq110 := (HeckeWeil.Money.protectCut _ qq109 qq72 (HeckeWeil.Money.relax _ _ (scale_pos q)) :);
                        have qq111 := (HeckeWeil.Money.protectCut _ qq103 (HeckeWeil.Money.DB.mulScale 1 0 (ParamV.P u)) (HeckeWeil.Money.NormLemma.rr qq9) qq110 :); have qq112 := (HeckeWeil.Money.DB.mulLogP _ _
                        (HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) qq111) :); have qq113 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq81 qq85 (HeckeWeil.Money.flipEq _ _ qq112) :); have qq122 := (HeckeWeil.Money.DB.Same.pos
                        (HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)) qq111 :); have qq123 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq122) :); have qq124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq116 qq121 qq123 :);
                        have qq133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq129 qq132 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ qq5 (@HeckeWeil.Money.DB.Same.pos qq5 _ (HeckeWeil.Money.DB.scaleSame 7 0 qq5)
                        (HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) qq111)))) :); have qq137 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq132 (HeckeWeil.Money.payRight _ _ _ qq126 _ qq136) (@HeckeWeil.Money.DB.logPosLt _ qq14
                        (@HeckeWeil.Money.DB.Same.pos qq5 _ (HeckeWeil.Money.DB.scaleSame 7 0 qq5) (HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) qq111)) qq59) :); have qq165 := (HeckeWeil.Money.protectCut _ qq164
                        (HeckeWeil.Money.DB.mulScale 1 0 (ParamV.P u)) (HeckeWeil.Money.NormLemma.rr qq9) qq110 :); have qq166 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq9) _
                        (HeckeWeil.Money.scale 2 qq7) _ qq144 qq110 qq165 :); have qq167 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq126 _ qq139) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq142 qq143) qq166 :);
                        have qq168 := (HeckeWeil.Money.stepLT _ _ _ qq133 (HeckeWeil.Money.stepTL _ _ _ qq137 qq167) :); have qq169 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq113 qq124) qq168 :);
                        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq75 qq169) :)
                      exact Classical.byContradiction qq171)) ha

variable (w : FinEmb d.K d.arena.p)

def day : c.P.Eye where
  family := c.S.bases c.dose.hist c.slot
  v := ⟨_,w⟩
  depth := u.P
  precision := 10 * scale c.q * u.P
  safe := c.l.safe
  depth_nn := u.P_pos.le
  precision_nn := by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      let q3 := scale c.q
                      have q8 := fun (q4 : HeckeWeil.Money.NormLemma.qp 9 0 * (ParamV.P u * q3) < 0) => have q7 := (fun (q5 : 0 ≤ ParamV.P u * q3) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn _ _
                        (@HeckeWeil.Money.DB.scaleSame 9 0 _) q5) q4 :); (HeckeWeil.Money.refuteLe _ _ q7 :)
                      have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.rr q3)
                      have q10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q9 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ q10 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
                        (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                      have q12 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q11
                      have q14 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                      have q15 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                      have q16 := HeckeWeil.Money.Translate.r_le _ _ _ _ q15 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                      have q17 := HeckeWeil.Money.Translate.yes _ _ q16 (@And.left _ _ (@ParamV.P_bounds u))
                      have q18 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.stepLL _ _ _ q14 q17) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                      have q20 := fun (q1 : ¬0 ≤ 10 * q3 * ParamV.P u) => have q13 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q12 q1) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q8 q13) q18 :)
                      exact Classical.byContradiction q20)
  power := fun _ hx =>
    Tower.Lat.down_anti _ (lo_large c.q (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                             let q3 := scale c.q
                                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             let q5 := ParamV.P u * q3
                                             let q6 := HeckeWeil.Money.scale 0 q5
                                             let q7 := HeckeWeil.Money.NormLemma.qp 7 0 * q5
                                             let q8 := HeckeWeil.Money.scale 1 q7
                                             let q9 := HeckeWeil.Money.NormLemma.qp 9 0 * q5
                                             let q10 := HeckeWeil.Money.scale 2 q9
                                             let q11 := q6 + (q8 + q10)
                                             have q12 := HeckeWeil.Money.payScale 1 1 (q6 + (q8 + HeckeWeil.Money.scale 1 q9)) q11 q9 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                               (@HeckeWeil.Money.payLeaf 1 1 _)))
                                             have q13 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 10 _ _ _ (@HeckeWeil.Money.payLeft 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10 _))) q12 (@HeckeWeil.Money.flipEq _ _
                                               (@HeckeWeil.Money.DB.mulScale 9 0 q5))
                                             have q14 := HeckeWeil.Money.payScale 1 1 (q6 + (HeckeWeil.Money.scale 0 q7 + q10)) q11 q7 (@HeckeWeil.Money.payRight 1 _ _ q6 q7 (@HeckeWeil.Money.payLeft 1 _ q8 q10 q7
                                               (@HeckeWeil.Money.payLeaf 0 1 q7)))
                                             have q15 := HeckeWeil.Money.payLe _ _ _ _ _ _ q14 (@HeckeWeil.Money.payScale 1 8 _ _ q5 (@HeckeWeil.Money.payLeft 8 q6 _ _ q5 (@HeckeWeil.Money.payLeaf 0 8 q5))) (@HeckeWeil.Money.weakenEq q8 _
                                               (@HeckeWeil.Money.DB.mulScale 7 0 q5))
                                             have q16 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr q3)
                                             have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q16 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                             have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ q17 (@HeckeWeil.Money.NormLemma.tr _ _ q7 (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q5
                                               (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                                             have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.rr q3)
                                             have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q19 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                             have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (@HeckeWeil.Money.NormLemma.tr _ _ q9 (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q5
                                               (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                                             have q23 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payLeaf 1 1 q9)
                                             have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q5) _ q23
                                             have q25 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                                             have q26 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q5) _ q25
                                             have q28 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                             have q29 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                               (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                             have q30 := HeckeWeil.Money.Translate.r_le _ _ _ _ q29 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                             have q31 := HeckeWeil.Money.Translate.yes _ _ q30 (@And.left _ _ (@ParamV.P_bounds u))
                                             have q32 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.stepLL _ _ _ q28 q31) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
                                             have q33 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 8 q5 + (q8 + HeckeWeil.Money.scale 1 q9))
                                             have q34 := HeckeWeil.Money.payLeft _ _ _ (q8 + HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 8 2 q5)
                                             have q37 := fun (q1 : ¬8 * q3 * ParamV.P u ≤ 10 * q3 * ParamV.P u) => have q22 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q18 q21) q1 :);
                                               have q27 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q24 q26 (HeckeWeil.Money.refuteLe _ _ q22) :); have q35 := (HeckeWeil.Money.stepTL _ _ _ q27 (HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q34 q32) :);
                                               have q36 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q13 q15) q35 :); (HeckeWeil.Money.crash _ q36 :)
                                             exact Classical.byContradiction q37)))
      ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
  sends h :=
    c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
      d.arena.unram h.integral

lemma iris_day (x : c.Flag) : (c.day w).iris x = c.screen w x := rfl

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
