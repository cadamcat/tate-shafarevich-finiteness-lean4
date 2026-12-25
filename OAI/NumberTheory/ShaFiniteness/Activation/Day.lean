-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Screen
public import OAI.NumberTheory.ShaFiniteness.Activation.Show
public import OAI.NumberTheory.ShaFiniteness.Activation.Dawn
public import OAI.NumberTheory.ShaFiniteness.FS.Charged
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit

/-!
# The charged Eye
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene
open OAI.NumberTheory.RankCircuits EC

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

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
                                           have qq2 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u)) 50
                                           have qq3 := HeckeWeil.Money.DB.mulNN _ _ qq2 (HeckeWeil.Money.relax _ _ (scale_pos q))
                                           have qq4 := HeckeWeil.Money.DB.Same.nn (@HeckeWeil.Money.DB.scaleSame 7 0 _) qq3
                                           have qq5 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr (scale q))
                                           have qq6 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                           have qq7 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq6 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                           have qq8 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                                           have qq9 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                                             (HeckeWeil.Money.NormLemma.tr _ _ _ qq7 qq8)
                                           have qq10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq5 qq9
                                           have qq11 := HeckeWeil.Money.NormLemma.tr _ _ _ qq10 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                             (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ _)))
                                           have qq12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                           have qq13 := HeckeWeil.Money.Translate.r_le (8 * scale q * Param.P u) _ _ _ qq11 (HeckeWeil.Money.NormLemma.rr a)
                                           have qq14 := HeckeWeil.Money.stepLL _ _ _ qq4 (HeckeWeil.Money.Translate.yes _ _ qq13 ha)
                                           have qq16 := fun (qq1 : ¬0 ≤ a) => HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.refuteLe _ _ qq1) qq14
                                           exact Classical.byContradiction qq16)),
    le_sub_iff_add_le, le_div_iff₀ (actSlot q).pos']
  have he : (actSlot q).err d.arena.p = Real.log d.arena.p.val := by
    rw [OAI.NumberTheory.RankCircuits.Square.Stamp.err, actSlot_t, actSlot_a,
      mul_div_cancel_left₀ _ (scale_pos _).ne']
  rw [he]
  apply le_trans (mul_le_mul (add_le_add le_rfl d.arena.p_small) (actSlot q).b_le
    (actSlot q).pos'.le (show 0 ≤ u.P + 2 * u.P by (set_option backward.isDefEq.respectTransparency false in
                                                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have qq3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                    have qq4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq3 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                    have qq5 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                                                    have qq6 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                                                      (HeckeWeil.Money.NormLemma.tr _ _ _ qq4 qq5)
                                                    have qq7 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq6
                                                    have qq8 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq6 qq7
                                                    have qq9 := HeckeWeil.Money.Translate.r_le _ (Param.P u + 2 * Param.P u) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq8
                                                    have qq12 := fun (qq1 : ¬0 ≤ Param.P u + 2 * Param.P u) => have qq10 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq9 qq1) :);
                                                      (HeckeWeil.Money.badPair _ _ qq10 (@HeckeWeil.Money.DB.addNN _ _ (@HeckeWeil.Money.DB.evenNN _ 50) (@HeckeWeil.Money.DB.Same.nn _ _ (@HeckeWeil.Money.DB.scaleSame 1 0 _)
                                                      (@HeckeWeil.Money.DB.evenNN _ 50))) :)
                                                    exact Classical.byContradiction qq12)))
  rw [actSlot_a]
  exact le_trans (by (set_option backward.isDefEq.respectTransparency false in
                      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let qq3 := scale q
                      let qq4 := (Param.P u + 2 * Param.P u) * (2 * qq3)
                      have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                      let qq6 := 8 * qq3 * Param.P u
                      let qq7 : ℝ := Nat.cast (Param.r u) ^ 100
                      let qq8 := Real.log (HeckeWeil.Money.NormLemma.qp 7 0 * (qq3 * qq7))
                      let qq9 := HeckeWeil.Money.scale 1 qq8
                      let qq10 := HeckeWeil.Money.NormLemma.qp 1 0 * qq7
                      let qq11 := Real.log qq10
                      let qq12 := HeckeWeil.Money.scale 1 qq11
                      let qq13 := qq7 + qq10
                      let qq14 := qq3 * qq13
                      let qq15 := Real.log qq14
                      let qq16 := HeckeWeil.Money.scale 1 qq15
                      let qq17 := HeckeWeil.Money.scale 1 (Real.log qq13)
                      let qq18 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * qq14)
                      let qq19 := qq16 + (qq17 + HeckeWeil.Money.scale 1 qq18)
                      let qq20 := qq9 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + qq12) + qq19
                      have qq21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                      let qq22 := HeckeWeil.Money.scale 1 (Real.log qq7)
                      let qq23 := Real.log (qq3 * qq7)
                      let qq24 := HeckeWeil.Money.scale 1 qq23
                      let qq25 := qq22 + (qq24 + HeckeWeil.Money.scale 1 (Real.log qq3))
                      have qq26 := HeckeWeil.Money.payLeft _ _ _ qq20 _ (HeckeWeil.Money.payLeft _ _ _ qq25 _ qq21)
                      have qq27 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) qq26 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                      have qq28 := HeckeWeil.Money.payLeaf 0 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq28
                      have qq30 := HeckeWeil.Money.payLeft _ _ _ qq20 _ (HeckeWeil.Money.payLeft _ _ _ qq25 _ qq29)
                      let qq31 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + qq25
                      let qq32 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + qq25
                      have qq33 := HeckeWeil.Money.payScale 1 3 (qq31 + qq20) (qq32 + qq20) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq30
                      have qq34 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
                      have qq35 := HeckeWeil.Money.payRight _ _ _ qq9 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq34)
                      have qq36 := HeckeWeil.Money.payRight _ _ _ qq31 _ (HeckeWeil.Money.payLeft _ _ _ qq19 _ qq35)
                      have qq37 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq33 qq26) qq36 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
                      have qq38 := HeckeWeil.Money.payRight _ _ _ qq24 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log qq3))
                      have qq39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq7)) _ qq38
                      have qq40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ qq39
                      let qq41 := qq9 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + qq12) + qq19
                      have qq42 := HeckeWeil.Money.payLeft _ _ _ (qq24 + HeckeWeil.Money.scale 1 (Real.log qq3)) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log qq7))
                      have qq43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ qq42
                      have qq44 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq40) (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq43)
                      have qq45 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq3)) _ (HeckeWeil.Money.payLeaf 1 1 qq23)
                      have qq46 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq7)) _ qq45
                      have qq47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ qq46
                      have qq48 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have qq49 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                      have qq50 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                      have qq51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq50
                      have qq52 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq51
                      have qq53 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq49 qq52) (Param.r_eq u)
                      have qq54 := HeckeWeil.Money.stepTL _ _ _ qq48 (HeckeWeil.Money.flipEq _ _ qq53)
                      have qq55 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) (HeckeWeil.Money.DB.evenPos _ 100 qq54)
                      have qq56 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq55)
                      have qq57 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq44 (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq47) qq56
                      have qq58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ (HeckeWeil.Money.payLeaf 0 1 qq11)
                      have qq59 := HeckeWeil.Money.payLeft _ _ _ qq19 _ (HeckeWeil.Money.payRight _ _ _ qq9 _ qq58)
                      let qq60 := HeckeWeil.Money.scale 2 qq23 + HeckeWeil.Money.scale 0 (Real.log qq3)
                      have qq61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + (HeckeWeil.Money.scale 0 (Real.log qq7) + qq60)) _ qq59
                      let qq62 := HeckeWeil.Money.scale 0 qq11
                      let qq63 := qq9 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + qq62)
                      let qq64 := qq63 + qq19
                      have qq65 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq65
                      have qq67 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq7) + qq60) _ qq66
                      have qq68 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq64 _ qq67) (@HeckeWeil.Money.payLeft 1 _ _ qq64 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ qq22 qq60 _
                        (HeckeWeil.Money.payLeaf 0 1 (Real.log qq7)))))
                      have qq69 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 qq7) (HeckeWeil.Money.DB.evenPos _ 100 qq54)
                      have qq70 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq69)
                      have qq71 := HeckeWeil.Money.stepLL _ _ _ qq57 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq61 qq68 qq70)
                      have qq72 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq27 qq37) qq71
                      have qq73 := HeckeWeil.Money.payRight _ _ _ qq63 _ (@HeckeWeil.Money.payRight 1 _ _ qq16 qq18 (@HeckeWeil.Money.payRight 1 _ _ qq17 qq18 (@HeckeWeil.Money.payLeaf 0 1 qq18)))
                      let qq74 := qq22 + qq60
                      have qq75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + qq74) _ qq73
                      let qq76 := qq17 + HeckeWeil.Money.scale 0 qq18
                      let qq77 := qq16 + qq76
                      have qq78 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq78
                      have qq80 := HeckeWeil.Money.payLeft _ _ _ (qq63 + qq77) _ (HeckeWeil.Money.payLeft _ _ _ qq74 _ qq79)
                      have qq81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + qq74) _ (@HeckeWeil.Money.payRight 1 qq77 _ qq63 qq15
                        (@HeckeWeil.Money.payLeft 1 qq16 _ qq76 qq15 (@HeckeWeil.Money.payLeaf 1 1 qq15)))
                      have qq82 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq49 (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have qq83 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                      have qq84 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                        (HeckeWeil.Money.NormLemma.tr _ _ _ qq82 qq83)
                      have qq85 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq84
                      have qq86 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq84 qq85
                      have qq87 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq3)
                      have qq88 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq86 qq87
                      have qq89 := HeckeWeil.Money.NormLemma.tr _ _ _ qq88 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq13 _) (@HeckeWeil.Money.NormLemma.tiass _ qq3 qq13))
                      have qq90 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr qq3)
                      have qq91 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq90 qq84
                      have qq92 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 7 0) qq3 qq7
                      have qq93 := HeckeWeil.Money.Translate.r_le qq4 qq6 _ _ qq89 (HeckeWeil.Money.NormLemma.tr _ _ _ qq91 qq92)
                      let qq98 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + (qq22 + (qq24 + HeckeWeil.Money.scale 0 (Real.log qq3)))
                      let qq99 := HeckeWeil.Money.scale 2 qq15 + qq76
                      have qq100 := HeckeWeil.Money.payLeft _ _ _ qq99 _ (@HeckeWeil.Money.payRight 1 _ _ qq9 _ (@HeckeWeil.Money.payLeft 1 _ _ qq62 _ qq34))
                      have qq101 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq100) (@HeckeWeil.Money.payLeft 1 qq98 _ _ qq23 (@HeckeWeil.Money.payRight 1 _ qq74 _ qq23
                        (@HeckeWeil.Money.payRight 1 _ qq60 qq22 qq23 qq45)))
                      let qq102 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + qq62
                      have qq103 := HeckeWeil.Money.payLeft _ _ _ qq102 _ (HeckeWeil.Money.payLeaf 1 1 qq8)
                      have qq104 := HeckeWeil.Money.payRight _ _ _ qq98 _ (HeckeWeil.Money.payLeft _ _ _ qq99 _ qq103)
                      have qq105 := HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos _ _ (@HeckeWeil.Money.DB.scaleSame 7 0 _) qq55))
                      have qq106 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq101 qq104 qq105
                      let qq107 := HeckeWeil.Money.scale 2 qq8 + qq102
                      have qq108 := HeckeWeil.Money.payRight _ _ _ qq107 _ (@HeckeWeil.Money.payLeft 1 qq16 _ qq76 qq15 (@HeckeWeil.Money.payLeaf 1 1 qq15))
                      have qq109 := HeckeWeil.Money.payRight _ _ _ qq107 _ (@HeckeWeil.Money.payRight 1 qq76 _ qq16 _ (@HeckeWeil.Money.payLeft 1 qq17 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                      let qq110 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + qq25
                      have qq111 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 qq98 _ _ _ (@HeckeWeil.Money.payRight 1 _ qq25 _ _ (@HeckeWeil.Money.payRight 1 _ _ qq22 _ qq38)))
                        (HeckeWeil.Money.payRight _ _ _ qq110 _ qq109)
                      have qq112 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u)) 50
                      have qq113 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 1 0 qq7) qq112
                      have qq114 := HeckeWeil.Money.DB.addPN _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq54) qq113
                      have qq115 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ (scale_pos q) qq114)
                      have qq116 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq108) qq111 (HeckeWeil.Money.weakenEq _ _ qq115)
                      let qq117 := qq9 + qq102
                      have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log qq13)) _ (HeckeWeil.Money.payLeaf 0 1 qq18)
                      have qq119 := HeckeWeil.Money.payRight _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq16 _ qq118)
                      have qq121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq18) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log qq13))
                      have qq122 := HeckeWeil.Money.payRight _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq16 _ qq121)
                      let qq123 := qq117 + qq19
                      have qq124 := HeckeWeil.Money.payLeaf 2 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have qq125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ qq124
                      have qq126 := HeckeWeil.Money.payLeft _ _ _ qq123 _ (HeckeWeil.Money.payLeft _ _ _ qq25 _ qq125)
                      have qq127 := HeckeWeil.Money.payScale 1 1 (qq110 + qq123) (qq32 + qq123) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq126
                      have qq128 := HeckeWeil.Money.payRight _ _ _ qq32 _ (@HeckeWeil.Money.payLeft 1 qq117 _ qq19 qq11 (@HeckeWeil.Money.payRight 1 qq102 _ qq9 qq11 (@HeckeWeil.Money.payRight 1 qq62 qq12 _ qq11
                        (HeckeWeil.Money.payLeaf 0 1 qq11))))
                      let qq130 := HeckeWeil.Money.scale 2 qq7
                      let qq134 := HeckeWeil.Money.scale 2 qq10
                      let qq135 := HeckeWeil.Money.scale 1 qq13
                      have qq136 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 qq7 + (qq134 + qq135)) (HeckeWeil.Money.scale 0 qq7 + (HeckeWeil.Money.scale 3 qq10 + qq135)) qq10 (@HeckeWeil.Money.payRight 1 _ _ _ qq10
                        (@HeckeWeil.Money.payLeft 1 qq134 _ _ qq10 (@HeckeWeil.Money.payLeaf 2 1 qq10)))
                      let qq138 := HeckeWeil.Money.scale 0 qq13
                      have qq139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 qq10 + qq138) _ (HeckeWeil.Money.payLeaf 0 1 qq7)
                      have qq140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq7) _ (@HeckeWeil.Money.payLeft 1 _ _ qq138 qq10 (@HeckeWeil.Money.payLeaf 3 1 qq10))
                      have qq142 := HeckeWeil.Money.payScale 1 2 (qq130 + (qq134 + qq138)) (qq130 + (HeckeWeil.Money.scale 4 qq10 + qq138)) qq10 (@HeckeWeil.Money.payRight 2 _ _ qq130 qq10 (@HeckeWeil.Money.payLeft 2 qq134 _ qq138 qq10
                        (@HeckeWeil.Money.payLeaf 2 2 qq10)))
                      have qq147 := fun (qq129 : HeckeWeil.Money.scale 1 qq10 = qq130) (qq131 : qq13 = qq13) (qq132 : 0 < qq7) => have qq137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq7
                        (@HeckeWeil.Money.payLeft 2 _ qq130 _ qq7 (@HeckeWeil.Money.payLeaf 0 2 qq7))) qq136 (@HeckeWeil.Money.flipEq _ qq130 qq129) :); have qq141 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (@HeckeWeil.Money.payRight 1 _ _ _ qq13 (@HeckeWeil.Money.payRight 1 _ qq135 _ qq13 (@HeckeWeil.Money.payLeaf 0 1 qq13))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq139 qq140) (HeckeWeil.Money.weakenEq _ _ qq131) :);
                        have qq146 := (fun (qq133 : qq134 < qq13) => have qq143 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq142 (@HeckeWeil.Money.payRight 1 _ _ qq130 qq13 (@HeckeWeil.Money.payRight 1 qq138 qq135 qq134 qq13
                        (@HeckeWeil.Money.payLeaf 0 1 qq13))) qq133 :); have qq144 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ qq7 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ qq130 _ qq7
                        (@HeckeWeil.Money.payLeaf 1 1 qq7)) qq132) qq143 :); have qq145 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq137 qq141) qq144 :); (HeckeWeil.Money.crash _ qq145 :) :);
                        (HeckeWeil.Money.refuteLt _ _ qq146 :)
                      have qq148 := HeckeWeil.Money.protectCut _ qq147 (HeckeWeil.Money.DB.mulScale 1 0 qq7) (HeckeWeil.Money.NormLemma.rr qq13) (HeckeWeil.Money.DB.evenPos _ 100 qq54)
                      have qq149 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq13) _ qq134 _ (@HeckeWeil.Money.Bridge.dyadic _ qq10 qq11 (@HeckeWeil.Money.Bridge.right qq10) 1) qq114 qq148
                      have qq150 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq110 _ qq122) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq127 qq128) qq149
                      have qq154 := fun (qq1 : ¬qq4 ≤ qq6) => have qq94 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq93 qq1) :); have qq95 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn _ _
                        (@HeckeWeil.Money.DB.scaleSame 7 0 _) (@HeckeWeil.Money.DB.mulNN qq3 qq7 (@HeckeWeil.Money.relax _ qq3 (scale_pos q)) (@HeckeWeil.Money.DB.evenNN _ 50))) qq94 :); have qq96 := (HeckeWeil.Money.weakenEq _ _
                        (HeckeWeil.Money.DB.mulLogP _ _ qq95) :); have qq97 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq75 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq80 qq81) qq96 :); have qq120 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (@HeckeWeil.Money.payRight 1 _ _ qq110 qq8 (@HeckeWeil.Money.payLeft 1 _ qq107 _ qq8 qq103)) (HeckeWeil.Money.payRight _ _ _ qq110 _ qq119) (@HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.DB.Same.pos _ _
                        (@HeckeWeil.Money.DB.scaleSame 7 0 _) qq55) qq94) :); have qq151 := (HeckeWeil.Money.stepLT _ _ _ qq116 (HeckeWeil.Money.stepTL _ _ _ qq120 qq150) :); have qq152 := (HeckeWeil.Money.stepLT _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ qq97 qq106) qq151 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq72 qq152) :)
                      exact Classical.byContradiction qq154)) ha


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
                      let q4 := 10 * q3 * Param.P u
                      let q6 : ℝ := Nat.cast (Param.r u)
                      let q7 := q6 ^ 100 * q3
                      have q12 := fun (q5 : q7 < 0) (q8 : (0 ≤ q6 ^ 100 :)) => have q11 := (fun (q9 : 0 ≤ q3) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q8 q9) q5 :); (HeckeWeil.Money.refuteLe _ _ q11 :)
                      have q17 := fun (q13 : HeckeWeil.Money.NormLemma.qp 9 0 * q7 < 0) => have q16 := (fun (q14 : 0 ≤ q7) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.Same.nn q7 _ (@HeckeWeil.Money.DB.scaleSame 9 0 q7) q14) q13 :);
                        (HeckeWeil.Money.refuteLe _ _ q16 :)
                      have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.rr q3)
                      have q19 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
                      have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ q19 (HeckeWeil.Money.NormLemma.rpnat q6 99)
                      have q21 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q20
                      have q22 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q18 q21
                      have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q7 (@HeckeWeil.Money.NormLemma.rr _)
                        (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                      have q24 := HeckeWeil.Money.Translate.r_le _ q4 _ _ (HeckeWeil.Money.NormLemma.rr 0) q23
                      have q28 := fun (q1 : ¬0 ≤ q4) => have q25 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q24 q1) :); have q26 := (HeckeWeil.Money.protectCut _ q12 (HeckeWeil.Money.protectCut _ q17 q25)
                        (HeckeWeil.Money.DB.evenNN q6 50) :); (HeckeWeil.Money.badPair _ _ q26 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :)
                      exact Classical.byContradiction q28)
  power := fun _ hx =>
    Tower.Lat.down_anti _ (lo_large c.q (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                             let q3 := scale c.q
                                             let q4 := 8 * q3 * Param.P u
                                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             let q6 := 10 * q3 * Param.P u
                                             let q7 := Nat.cast (Param.r u) ^ 100 * q3
                                             let q8 := HeckeWeil.Money.scale 0 q7
                                             let q9 := HeckeWeil.Money.NormLemma.qp 7 0 * q7
                                             let q10 := HeckeWeil.Money.scale 1 q9
                                             let q11 := HeckeWeil.Money.NormLemma.qp 9 0 * q7
                                             let q12 := HeckeWeil.Money.scale 2 q11
                                             let q13 := q8 + (q10 + q12)
                                             have q14 := HeckeWeil.Money.payScale 1 1 (q8 + (q10 + HeckeWeil.Money.scale 1 q11)) q13 q11 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                               (@HeckeWeil.Money.payLeaf 1 1 _)))
                                             have q15 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 10 _ _ _ (@HeckeWeil.Money.payLeft 10 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10 _))) q14 (@HeckeWeil.Money.flipEq _ _
                                               (@HeckeWeil.Money.DB.mulScale 9 0 q7))
                                             have q16 := HeckeWeil.Money.payScale 1 1 (q8 + (HeckeWeil.Money.scale 0 q9 + q12)) q13 q9 (@HeckeWeil.Money.payRight 1 _ _ q8 q9 (@HeckeWeil.Money.payLeft 1 _ q10 q12 q9
                                               (@HeckeWeil.Money.payLeaf 0 1 q9)))
                                             have q17 := HeckeWeil.Money.payLe _ _ _ _ _ _ q16 (@HeckeWeil.Money.payScale 1 8 _ _ q7 (@HeckeWeil.Money.payLeft 8 q8 _ _ q7 (@HeckeWeil.Money.payLeaf 0 8 q7))) (@HeckeWeil.Money.weakenEq q10 _
                                               (@HeckeWeil.Money.DB.mulScale 7 0 q7))
                                             have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.rr q3)
                                             have q19 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                             have q20 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q19 (HeckeWeil.Money.NormLemma.qp_nat 99)
                                             have q21 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
                                             have q22 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100)
                                               (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21)
                                             have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q18 q22
                                             have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (@HeckeWeil.Money.NormLemma.tr _ _ q9 (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q7
                                               (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                                             have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.rr q3)
                                             have q26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q25 q22
                                             have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.tiass _ q3 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q7
                                               (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q3 _)))
                                             have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q9) _ (HeckeWeil.Money.payLeaf 1 1 q11)
                                             have q30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q7) _ q29
                                             have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 0 1 q9)
                                             have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q7) _ q31
                                             have q34 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                             have q35 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
                                             have q36 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q35
                                             have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q36
                                             have q38 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q19 q37) (Param.r_eq u)
                                             have q39 := HeckeWeil.Money.stepTL _ _ _ q34 (HeckeWeil.Money.flipEq _ _ q38)
                                             have q40 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 q39) (scale_pos c.q)
                                             have q41 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 8 q7 + (q10 + HeckeWeil.Money.scale 1 q11))
                                             have q42 := HeckeWeil.Money.payLeft _ _ _ (q10 + HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 8 2 q7)
                                             have q45 := fun (q1 : ¬q4 ≤ q6) => have q28 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le q4 q6 _ _ q24 q27) q1 :); have q33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q30 q32
                                               (HeckeWeil.Money.refuteLe _ _ q28) :); have q43 := (HeckeWeil.Money.stepTT _ _ _ q33 (HeckeWeil.Money.payLt _ _ _ _ _ _ q41 q42 q40) :); have q44 := (HeckeWeil.Money.stepLT _ _ _
                                               (HeckeWeil.Money.stepLL _ _ _ q15 q17) q43 :); (HeckeWeil.Money.crash _ q44 :)
                                             exact Classical.byContradiction q45)))
      ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
  sends h :=
    c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
      d.arena.unram h.integral

lemma iris_day (x : c.Flag) : (c.day w).iris x = c.screen w x := rfl

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
