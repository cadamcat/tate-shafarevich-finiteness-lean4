-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Center
public import OAI.NumberTheory.ShaAV.Metric.Height
import OAI.NumberTheory.ShaFiniteness.Seed.Often

/-!
# Extracting requests from marked roots

For a switch the root is already the requested point (relative to the
auxiliary origin). For ordinary points we divide the root by D, gaining
a factor D² in height and paying only a small field cost; for the reduction
we get an unspecified D-torsion offset.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

variable {X : AV} {F K : Amb} [NumberField K] {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {T : Twist (X.auto d)} {a : X}

lemma Origin.fine (h : Origin S u p T K a)
    {L : Amb} [NumberField L] (hkl : K ≤ L) {b : X} (hb : X.Rat L b)
    (bud : EndBudget S u p L) : Fine S u p T L (a + b) :=
  ⟨h.le.trans hkl, fun _ ht => (h.grid _ ht).mono hkl,
    (h.defined.mono hkl).add_auto ((X.auto_defined_of_le d (h.le.trans hkl)).mpr hb),
    (d.mono (h.le.trans (le_alg K))).rat_add h.alg (hb.mono (le_alg L)),
    bud.unram, bud.logdeg, bud.disc, bud.exc⟩

variable [MetricKit] [X.Algebraic] [X.Standard]

private lemma ordinary_offset {b : X} {e : Pad p} (hs : X.slack (.fin e) = 1)
    (hu : (World.fin e).v u.D = 1)
    (hb : X.chord (.fin e) (u.D • b) (u.D • anchor T a e) < 1) :
    ∃ τ, u.D • τ = 0 ∧ X.chord (.fin e) (a+b) (T.ctr e + τ) < 1 := by
  have eq : a + b - T.ctr e = b - anchor T a e := by unfold anchor; abel
  have hc : X.chord (.fin e) (u.D • (a+b-T.ctr e)) 0 < 1 := by
    rwa [eq, smul_sub, X.chord_sub_zero hs]
  obtain ⟨τ, ht, h⟩ := X.exists_torsion_near hs hu hc
  refine ⟨τ, ht, ?_⟩
  rw [show a+b = T.ctr e + (a+b-T.ctr e) by abel, X.chord_add_left hs, h]
  exact hc

set_option maxHeartbeats 4000000 in
private lemma ordinary_height (h : Origin S u p T K a)
    {b : X} (hb : X.Rat alg b)
    (ht : X.height (u.D • b) ≤ u.X^2 * u.P) :
    X.height (a+b) ≤ u.P^2 / (u.D:ℝ)^2 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q1 := @AV.height_add_le qi2 _ qi4 qi3 _ _ (@Origin.alg _ _ d _ _ _ _ _ qi1 _ h) hb
   have q2 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ instIsStrictOrderedRing
   have q3 := @MulPosReflectLE.toMulPosReflectLT _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q2)
   let q5 : ℝ := Nat.cast (ParamV.D u)
   let q6 := q5 ^ 2
   have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   let q8 : ℝ := Nat.cast u.base.t
   have q9 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q8 q7
   let q10 : ℝ := Nat.cast (Param.r u.base)
   have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10
   have q12 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q12 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)))
   have q14 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q11 q13
   have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q14 (Param.r_eq u.base)
   have q16 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q15)
   have q17 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q16
   have q18 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q10 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q10 99))
   have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q21 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q19 q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q21 (@And.left _ _ (@ParamV.P_bounds u))
   have q23 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q17 q22
   have q24 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q23
   have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q20 q26
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q25 q29
   have q31 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q30
   have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q31 (ParamV.D_real u)
   have q33 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q24 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32)
   have q40 := fun (q34 : q5 ^ 2 ≤ 0) => have q38 := (fun (q35 : 0 < q5) => have q36 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q35 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q36 q34 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q38 :)
   have q41 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q5 2
   have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q43 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q42
   have q44 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 1
   have q45 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q43 q44
   have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q41 q45
   have q47 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q46
   have q52 := fun (q4 : ¬0 < q6) => have q48 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q47 q4 :); have q49 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q48 :);
     have q50 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q40 q49 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q33 q50 :)
   have q53 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q54 := AV.height X a + AV.height X b
   have q55 := @le_div_iff₀ _ _ _ q3 (2 * q54) (ParamV.P u ^ 2) _ (Classical.byContradiction q52)
   have q56 := @congrArg _ Prop _ _ (fun _a => _a) (propext q55)
   have q57 := @congrArg _ Prop _ _ (fun _a => _a ≤ ParamV.P u ^ 2) (@mul_assoc ℝ instSemigroup 2 q54 q6)
   have q58 := @mul_comm ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.toCommMagma q54 q6
   have q59 := @congrArg _ Prop _ _ (fun _a => 2 * _a ≤ ParamV.P u ^ 2) q58
   have q60 := @Distrib.leftDistribClass ℝ instDistribOfSemiring
   have q61 := @mul_add _ _ _ q60 q6 (AV.height X a) (AV.height X b)
   have q62 := @congrArg _ Prop _ _ (fun _a => 2 * _a ≤ ParamV.P u ^ 2) q61
   have q63 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q64 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q65 := @congrArg _ Prop _ _ (fun _a => _a ≤ ParamV.X u ^ 2 * ParamV.P u) (@AV.height_nsmul qi2 _ qi4 qi3 _ (ParamV.D u) hb)
   have q66 := @add_le_add _ _ _ q64 (@covariant_swap_add_of_covariant_add _ _ _ q64) _ _ _ _ (@le_refl ℝ instPreorder (q6 * AV.height X a)) (Eq.mp q65 ht)
   have q67 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q63 q66 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
   have q68 := @IsStrictOrderedRing.toIsOrderedRing _ _ _ instIsStrictOrderedRing
   have q69 := @AddGroup.existsAddOfLE ℝ instRing.toAddGroupWithOne.toAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
   have q70 := @Even.pow_nonneg _ _ _ q68 q69 _ (@even_two_mul ℕ Nat.instSemiring 1) q5
   have q71 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q63 (@Origin.height _ _ d _ _ _ _ _ qi1 _ h) q70
   have q72 := @le_refl ℝ instPreorder (ParamV.X u ^ 2 * ParamV.P u)
   have q73 := @add_le_add _ _ _ q64 (@covariant_swap_add_of_covariant_add _ _ _ q64) _ _ _ _ q71 q72
   have q74 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q63 q73 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
   have q79 := fun (q75 : ¬q6 ≠ 0) => have q76 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq q6 _ _ _ q46
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)) (@OAI.NumberTheory.HeckeWeil.Money.Translate.nnpos _ q75)) :); have q77 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q40 q76 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q33 q77 :)
   have q80 := @congrArg _ Prop _ _ (fun _a => 2 * (_a + ParamV.X u ^ 2 * ParamV.P u) ≤ ParamV.P u ^ 2) (mul_inv_cancel₀ (Classical.byContradiction q79))
   let q82 := log (ParamV.P u)
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q82
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q83
   let q85 := log q10
   let q86 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000 q85 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q86 _ q84
   let q88 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q8
   let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q88
   let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q89
   let q91 := log (ParamV.P u ^ 2)
   let q92 := q10 ^ 2
   let q93 := log q92
   let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q93
   let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q91 + q94
   let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q95
   let q97 := q90 + q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q97 _ q87
   let q99 := ParamV.P u * q92
   let q100 := log q99
   let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q100
   let q102 := 1 + q99
   let q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q102
   let q104 := log q103
   let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q104
   let q106 := log q102
   let q107 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
   let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q107
   let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q106 + q108
   let q110 := q101 + q105 + q109
   let q111 := log q88
   let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q111
   let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q112
   let q114 := log q8
   let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q114
   let q116 := log (q10 ^ 100)
   let q117 := q115 + (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q116 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q118 := q110 + (q113 + q117)
   have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q98
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q82
   let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q120
   let q122 := q121 + q86
   let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q82
   let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q123
   let q125 := q124 + q86
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2 (q122 + q97 + q118)
     (q125 + q97 + q118) q82 q119
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q94 q91
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q91))
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q128
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q129
   have q131 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 2
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q126 q130 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q131)
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q93
   let q134 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q91
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q134 _ q133
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q136
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q137
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q138
   let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q93
   let q141 := q134 + q140
   let q142 := q90 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q141)
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q86 _ q121 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ _ q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q85)))
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q143
   let q145 := q121 + (OAI.NumberTheory.HeckeWeil.Money.scale 433860017824196540915802624475504469606399999999999999999999999999999999999999999999999999999999996133613065157890105974733331724094368655605760 q85 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q142 + q118
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2 (q122 + q142 + q118) q145 q85 q144
   have q147 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 2)
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q146 q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q132 q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000 q85
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q150
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q151
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q152
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q153
   let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q85
   let q156 := q155 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q157 := q121 + q156 + q142
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 100 (q157 + q118) q145 q85 q154
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q116
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q159
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q161
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q162
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q163
   have q165 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 100
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q158 q164 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q165)
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q121 q156 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q120 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q116
   let q169 := q168 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q170 := q115 + q169
   let q171 := q110 + (q113 + q170)
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ q167
   let q173 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q120
   let q174 := q173 + q156
   let q175 := q174 + q142
   let q176 := q175 + q171
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q176 (q157 + q171) 1 q172
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q156 _ q173 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q155 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ q178
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q176 (q173 + (q155 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q142 + q171)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q179
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q177 q180 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q182 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q166 q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q149 q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q169 _ q115 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q185
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q186 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q141 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q189
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q190
   let q192 := q168 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q193 := q113 + (q115 + q192)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q110 + q193) _ q191
   have q195 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q194 q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q187 q196
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q109 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q105 q101 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q104)))
   let q199 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q141
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q174 + (q90 + q199)) _ q198
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q90 _ q199 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q89 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _)))
   let q202 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q104
   let q203 := q101 + q202
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q203 + q109 + q193) _ q201
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q109 _ q203 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q108 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q106)))
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q89 + q199)) _ q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 1
   have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 2
   have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q10 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q209 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q92
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ q11 q42) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q10 1))
   have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q210 q20
   have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q92 (ParamV.P u)
   have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q211 q212
   have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q213
   have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q42 q214
   have q216 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2
   have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q20 q42
   have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1
   have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q217 q218
   have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q216 q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q215 q220
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q88
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q228
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q199 _ q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q230
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q106
   let q233 := q232 + q108
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q203 + q233 + q193) _ q231
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q233 _ q203 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q108 _ q232 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q107)))
   let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q88
   let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   let q238 := q237 + q199
   let q239 := q174 + q238
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q235
   have q241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q242 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q241 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q7)
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q240 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q242)
   let q244 := q232 + OAI.NumberTheory.HeckeWeil.Money.scale 833691798956299235485267788207832118067199999999999999999999999999999999999999999999999999999999992570472164421043733049487578607083296632340480 q107
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q101 q202 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q100))
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _ q245
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q246
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q173 _ q156 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q120 _ _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q82)))
   let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q100
   let q250 := q249 + q202
   let q251 := q250 + q244
   let q252 := q251 + q193
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q252 _ q248
   let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q82
   let q255 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q254 + q156
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q199 _ q237 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q141 _ _ q93 q135))
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q252 _ q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q253 q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q16
   have q260 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q23 q259
   have q261 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q260
   have q262 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q247 q258 q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q243 q263
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q268
   let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q114
   let q271 := q270 + q192
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q269
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q272
   let q274 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + (q134 + q94)
   let q275 := q255 + (q237 + q274)
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q273
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q271 _ q113 q114
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q270 q115 q192 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q114)))
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q277
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q276 q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q111
   have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q280
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q281
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q282
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q283
   have q294 := fun (q285 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q286 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q288 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q285 :); have q289 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q286 :); have q292 := (fun (q287 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q290 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q289 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q287) :);
     have q291 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q288 q290 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q291 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q292 :)
   have q295 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q294 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q296 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q298 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q299 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q300 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q299 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q301 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q297 q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q301 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q303 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q296 q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q303
   have q305 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q304 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
   have q306 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q305 (Param.t_big u.base)
   have q307 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q295 q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q308
   have q310 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q284 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q309)
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ q237 q274 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q236 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _)))
   let q312 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q111
   let q313 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q312
   let q314 := q251 + (q313 + q271)
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q311
   let q316 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   let q317 := q316 + q274
   let q318 := q255 + q317 + q314
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q318 (q275 + q314) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q315
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q254 _ q320
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q156 _ q321
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q322
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _ q323
   let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q254
   let q326 := q325 + q156 + q317
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q318 (q326 + q314) 1 q324
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q319 q327 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q329 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q310 q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q169 q192 q270 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q170 q313 q114
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q270 q115 q169 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q114)))
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q333
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q332 q334 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q8 (@exp_pos _) q306)
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q108 _ q232 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q107))
   let q337 := q313 + q170
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q337 _ q336
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316170240 q85
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q340
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q342
   let q344 := q250 + q233
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q344 + q337) _ q343
   have q346 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q15)
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q345 q346
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q325 _ q86 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q254 q123 _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q82)))
   let q349 := q313 + q117
   let q350 := q344 + q349
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ q348
   have q352 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q17 q22
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ _ q116
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q337 q344 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q117 q170 q313 q116 q161))) q351 q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q347 q353
   have q355 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q335 q354
   have q356 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q329 q355
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q134 q94 q91
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q91))
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q316 _ q357
   let q359 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q123
   let q360 := q359 + q86
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _ q358
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ q361
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q349 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q250 _ q233 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q202 q105 q249 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q104)))
   let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q95
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q360 + (q316 + q364)) _ q363
   have q366 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q23
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 q316 _ q364 q88
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 q236 _ _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 q88)))
   let q370 := q249 + q105
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q370 + q233 + q349) _ q369
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 _) q371 q308
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q370 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q232 q108 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q106))
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q349 _ q374
   let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 q88
   let q377 := q360 + (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376 + q364)
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q375
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q379
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q364 _ q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _ q381
   let q383 := q370 + q109 + q349
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q383 _ q382
   let q385 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376
   let q386 := q360 + (q385 + q364)
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q377 + q383) (q386 + q383) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q384
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q349 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q370 _ q109 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q249 q101 q105 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q100)))
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ q388
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q387 q389
   have q391 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q102
   have q394 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q102
   have q399 := fun (q392 : 0 < q103) => have q397 := (fun (q393 : q102 ≤ 0) => have q395 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q394 q393 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q395 q392 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q397 :)
   let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q99
   let q405 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q102
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q404 + q405) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q405 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q99)
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) _ q407
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q406 q408
   let q412 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q99
   let q413 := q412 + q405
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q413) (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q413) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1))
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q102
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q412 _ q415
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q416
   let q419 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q102
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q404 + q419)) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q412 + q419)) q99
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q99 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q404 q412 _ q99 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q99)))
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q419 _ q404 q102 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q102))
   have q427 := fun (q401 : q102 = q102) (q402 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q102) => have q410 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q401 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q102 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q404 q102 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q102))) q409 q410 :);
     have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q414 q417 q402 :); have q425 := (fun (q403 : q404 ≤ q102) => have q422 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q420 q421 q403 :);
     have q423 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q418 q422 :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q411 q423 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q424 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q425 :)
   have q428 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q102
   have q435 := fun (q429 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q106) (q430 : 0 < q102) => have q433 := (fun
     (q431 : q102 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q102 q106 q391 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q430 q431) q429 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q433 :)
   let q437 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q85
   let q438 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q85
   let q439 := q82 + q93
   let q441 := q111 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q85
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q459
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q460
   let q462 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q88
   let q463 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q93
   let q464 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log 1) + q463
   let q465 := q462 + q464
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ q461
   let q467 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q100 + q232
   let q468 := OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q107
   let q469 := q467 + (q468 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q470 := q112 + q115
   let q471 := q469 + (q470 + q169)
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q471 _ q466
   let q473 := q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q85 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q474 := OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q85 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q475 := q124 + q474
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2 (q473 + q465 + q471)
     (q475 + q465 + q471) q85 q472
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q464 _ q462 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q463 _ _ q93
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q93)))
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q471 _ q477
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q85
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q480
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q481
   let q483 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q93
   let q484 := q462 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log 1) + q483)
   have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q482
   have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q471 _ q485
   let q487 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q85
   let q488 := q487 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q489 := q124 + q488 + q484
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 100 (q489 + q471)
     (q473 + q484 + q471) q85 q486
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q469 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q169 _ q470 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q168 _ _ q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q116)))
   have q492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q489 _ q491
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q124 q488 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q123 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q116
   let q497 := q496 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q498 := q469 + (q470 + q497)
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q498 _ q495
   let q500 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q123
   let q501 := q500 + q488
   let q502 := q501 + q484
   let q503 := q502 + q498
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q503 (q489 + q498) 1 q499
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q488 _ q500 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q487 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q498 _ q505
   have q507 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q503 (q500 + (q487 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q484 + q498)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q506
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q469 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q497 _ q470 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q496 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q510 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q502 _ q509
   have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999923598782131810133367812743015597105859264512
     (log 1)
   have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ q514
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q462 _ q515
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q516
   let q518 := q496 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q519 := q470 + q518
   let q520 := q469 + q519
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q517
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q88
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q524
   let q526 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q483
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q526 _ q525
   have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q527
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q528
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q107
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q530
   have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q467 _ q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q532
   let q534 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q501 + (q534 + q526)) _ q533
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q83
   have q539 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ q538
   let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q463
   let q541 := q534 + q540
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q541 _ q539
   let q543 := OAI.NumberTheory.HeckeWeil.Money.scale 1735440071296786163663210497902017878425599999999999999999999999999999999999999999999999999999999984534452260631560423898933326896377474622423040 q107
   let q544 := q543 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q545 := q467 + q544 + q519
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q545 _ q542
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q93
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q547
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q534 _ q548
   have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q549
   have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q545 _ q550
   have q552 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q546 q551
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q467 _ q544 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q232 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q100)))
   let q554 := q173 + q488
   let q555 := q554 + q541
   have q556 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q553
   let q558 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q100 + q232
   have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q558 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q543 _ q268)
   have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q112 + q270 + q518) _ q559
   have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q560
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q558 + q544) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q470 q518 q114
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q270 q115 q112 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q114)))
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q562
   have q564 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q561 q563
   let q565 := q558 + (q543 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q565 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q518 q111
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q112 q312 q270 q111 q280))
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q566
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q554 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ q534 q540 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q236 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _)))
   let q573 := q312 + q270
   let q574 := q565 + (q573 + q518)
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q572
   let q576 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236 + q540
   let q577 := q554 + q576 + q574
   have q578 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q577 (q555 + q574) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q575
   have q579 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q554 _ q576 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q173 _ q488 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q120 _ q320)))
   let q580 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q120
   let q581 := q580 + q488 + q576
   have q582 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q577 (q581 + q574) 1 q579
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q496 _ q584
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q585
   have q587 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q565 _ q586
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q581 _ q587
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q565 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q573 _ q497 q114
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q270 q115 q312 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q114)))
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q581 _ q589
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q530
   have q594 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q558 _ q593
   let q595 := q312 + q115
   let q596 := q595 + q497
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q594
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q581 _ q597
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311211520 q85
   have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q599
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q580 _ q600
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q576 _ q601
   let q603 := q468 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q604 := q558 + q603
   have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q604 + q596) _ q602
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q116
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q607
   have q609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q595 _ q608
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q604 _ q609
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q580 + q474 + q576) _ q610
   let q612 := q595 + q169
   let q613 := q604 + q612
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q576 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q580 q359 q474 q82
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q120 q123 _ q82 q83)))
   have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311209787 q88
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q618
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q540 _ q619
   let q621 := q359 + q474
   have q622 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ q620
   have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q622
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q603 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q232 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q100))
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q612 _ q625
   let q627 := OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311209787 q88
   let q628 := q621 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q627 + q540)
   have q629 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q628 _ q626
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q612 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q467 _ q603 q106
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q232 _ _ q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q106)))
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q628 _ q630
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q627 _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q540 _ q635
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ q636
   let q638 := q467 + q603 + q612
   have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q638 _ q637
   let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q627
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q628 + q638)
     (q621 + (q640 + q540) + q638) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q639
   have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q540 _ q640 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q463 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _)))
   have q643 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q638 _ q642
   have q644 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q641 q643
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q464 _ q640 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q463 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 589709341873986357182028194679254310453248 _)))
   have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q638 _ q646
   have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 q640 _ q464 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q627 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496 _)))
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q638 _ q648
   let q650 := q621 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q627 + q464)
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q621 + (q640 + q464) + q638) (q650 + q638) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q649
   have q652 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q650 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q469 q612 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q603 _ q467 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q468 _ q268)))
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q651 q652
   have q654 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q655 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q654 2
   let q659 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q627 + q464
   let q660 := q475 + q659
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q612 q469 q111
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q470 q595 q169 q111 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q112 q312 q115 q111 q280)))
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q662
   have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q474 _ q663
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q664
   let q666 := q469 + q612
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q666 _ q665
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q661 q667
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 75482795759870253719299608918944551738015744
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q627 _ q669
   have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q464 _ q670
   have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ q671
   have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q666 _ q672
   let q674 := q650 + q666
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q674 (q621 + q659 + q666) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q673
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q675
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q668 q676
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q660 + q471) q674 q441 q677
   have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q462 q464 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q627 _ _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311209787 1733 q88)))
   have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q471 _ q679
   have q689 := fun (q436 : q93 = q437 → q116 = q438 → log 1 = 0 → q107 = q88 → q100 = q439 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q107 ≤ q85 → q116 ≤ q82 → 0 < q88 → q100 < q106 → q106 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q440 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q441 ≤ q88) (q442 : q100 < q106) (q443 : q111 = log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q114) (q444 : 0 < q88)
     (q445 : q100 = q439) (q446 : q116 ≤ q82) (q447 : q107 ≤ q85) (q448 : q107 = q88) (q449 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q114) (q450 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q451 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q452 : log 1 = 0) (q453 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q454 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q455 : q116 = q438) (q456 : q93 = q437) (q457 : @LT.lt ℝ _ 0 1) => have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q478 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q456) :);
     have q493 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q490 q492 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q455) :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q479 q493 :);
     have q508 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q504 q507 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q454) :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q506 q510
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q453) :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q508 q511 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q494 q512 :);
     have q522 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q452 :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q521
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999923598782131810133367812743015597105859264512 _) q522 :);
     have q536 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 q535 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q448) :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q523 q536 :);
     have q557 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q552 q556 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q445) :); have q568 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q564 q567
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q111 _ q443) :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q557 q568 :); have q570 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q537 q569 :);
     have q571 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q513 q570 :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q578 q582 q450 :);
     have q591 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q588 q590 q449 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q583 q591 :);
     have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q598 q605 q447 :); have q615 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q614 q446 :);
     have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q606 q615 :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q592 q616 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992267226130315780211949466663448188737311209787 _) q623 q444 :);
     have q632 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q629 q631 q442 :); have q633 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q624 q632 :);
     have q681 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q678 q680 q440 :); have q687 := (fun (q458 : q106 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) =>
     have q645 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q631 q644 q458 :); have q656 := (q436 q456 q455 q452 q448 q445 q451 q447 q446 q444 q442 q458 :); have q657 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q655 q457 q656 :);
     have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q647 q653 q657 :); have q682 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q658 q681 :); have q683 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q645 q682 :);
     have q684 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q633 q683 :); have q685 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q617 q684 :); have q686 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q571 q685 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q686 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q687 :)
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772400 35448 q85
   let q703 := OAI.NumberTheory.HeckeWeil.Money.scale 1807848 q88
   let q704 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q704 _ q702
   let q706 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q82
   let q707 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q706
   have q708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q707 _ q705
   let q709 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q93
   let q710 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q100
   let q711 := q709 + q710
   let q712 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q106
   let q713 := OAI.NumberTheory.HeckeWeil.Money.scale 1807848 q107
   let q714 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q116
   let q715 := q712 + (q713 + q714)
   let q716 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + q711 + q715
   have q717 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q708
   let q718 := q707 + (OAI.NumberTheory.HeckeWeil.Money.scale 1772400 q85 + q704)
   let q719 := OAI.NumberTheory.HeckeWeil.Money.scale 1807848 q85
   let q720 := q719 + q704
   have q721 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 2 (q718 + q716) (q707 + q720 + q716) q85 q717
   have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q709 _ q710 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q93))
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ q722
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q718 _ q723
   let q726 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q93 + q710
   let q727 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + q726
   let q728 := q727 + q715
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q728 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1772400 _ _ q707 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1772400 q487 _ q704 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1772400 q85)))
   let q730 := q707 + (q487 + q704)
   have q731 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 100 (q730 + q728) (q718 + q728) q85 q729
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q727 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q712 q116 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q714 _ q713 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q116)))
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q730 _ q732
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 (log 1)
   have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q735
   let q737 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q116
   let q738 := q712 + (q713 + q737)
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q736
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q730 _ q739
   have q745 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q707 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 _ q704 q487 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 q236 q703 _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1807848 q88)))
   let q746 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q726
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q746 + q738) _ q745
   have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q746 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 _ _ q712 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1807848 q713 _ q737 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1807848 1807848 q107)))
   let q749 := q487 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236)
   let q750 := q707 + q749
   have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q748
   let q753 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q711
   let q754 := q712 + (OAI.NumberTheory.HeckeWeil.Money.scale 3615696 q107 + q737)
   have q755 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q753 + q754) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ q707 q749 q82 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q120 q706 _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q82)))
   have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q709 _ q710 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q93))
   have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q754 _ q756
   have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q757
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q755 q758
   have q760 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q710 _ q709 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q100))
   have q761 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q754 _ q760
   let q762 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q120 + q749
   have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q762 _ q761
   have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
   have q766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q765
   have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ q766
   let q768 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + (q709 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q100)
   let q769 := q768 + q754
   have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q769 _ q767
   let q771 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q120
   let q772 := q771 + q749 + q769
   have q773 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q772 (q762 + q769) 1 q770
   have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q774
   have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q487 _ q775
   have q777 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q771 _ q776
   have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q769 _ q777
   let q779 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   let q780 := q771 + (q487 + q779)
   have q781 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q772 (q780 + q769) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q778
   have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q768 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 _ _ q712 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1807848 q713 _ q737 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1807848 1807848 q107)))
   have q787 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q786
   have q788 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q768 + q738) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 _ _ q771 q85 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1807848 q487 q719 q779 q85
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1807848 q85)))
   have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q768 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q712 q116 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q714 q737 q713 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q116)))
   let q791 := q719 + q779
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q771 + q791) _ q790
   have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q82
   have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q793
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q791 _ q794
   let q796 := q768 + q715
   have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q795
   let q799 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q706
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 q779 _ q719 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1807848 q236 q703 _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1807848 q88)))
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q800
   let q805 := q799 + (q719 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q703))
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q715 _ q753 q106 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q712 _ _ q106
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q106)))
   have q808 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q703 _ q808
   have q810 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q719 _ q809
   have q811 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ q810
   let q812 := q753 + q715
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q812 _ q811
   let q814 := q799 + (q719 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q703))
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q805 + q812) (q814 + q812) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q813
   have q816 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q814 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q753 _ q715 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q711 _ q735))
   have q817 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q815 q816
   have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q704 _ q719 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q703 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q820 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q819
   have q821 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q799 + q720 + q716) (q814 + q716) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q820
   have q829 := fun (q690 : q93 = q437) (q691 : q116 = q438) (q692 : log 1 = 0) (q693 : q107 = q88) (q694 : q100 = q439) (q695 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q696 : q107 ≤ q85) (q697 : q116 ≤ q82) (q698 : 0 < q88) (q699 : q100 < q106) (q700 : q106 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) => have q725 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q721 q724 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q690) :);
     have q734 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q731 q733 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q691) :); have q741 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q692 :);
     have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q740 (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) q741 :); have q743 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q734 q742 :);
     have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q725 q743 :); have q752 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q747 q751 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q693) :);
     have q764 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q759 q763 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q694) :); have q782 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q773 q781 q695 :);
     have q783 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q764 q782 :); have q784 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q752 q783 :); have q785 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q744 q784 :);
     have q789 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q787 q788 q696 :); have q798 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q792 q797 q697 :); have q802 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 1807848 _) q801 q698 :); have q803 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q798 q802 :); have q804 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q789 q803 :);
     have q807 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q796 _ q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q753 q768 q715 q100 q760)) q806 q699 :);
     have q818 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q806 q817 q700 :); have q827 := (fun (q701 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q822 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q821 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q716 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q799 q707 q720 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q706 _ q765))) q701 :); have q823 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q818 q822 :); have q824 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q807 q823 :);
     have q825 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q804 q824 :); have q826 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q785 q825 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q826 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q827 :)
   have q830 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q829
   have q831 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q99
   let q835 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q99
   have q836 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q835 + q419) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
   have q837 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q835 _ q419 q99 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q99))
   have q838 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q836 q837
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q102
   have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q835 _ q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q835 _ q419 q99 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q99))
   have q849 := fun (q832 : q102 = q102) (q833 : @LT.lt ℝ _ 0 1) => have q839 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q838 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q102
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q419 _ q835 q102 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q102))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q832) :); have q847 := (fun (q834 : q102 ≤ q99) =>
     have q844 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q842 q843 q834 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q844 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)) q833) :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q839 q845 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q846 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q847 :)
   have q850 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q849 q428 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q851 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q831 _ _ _ q391 q260 q850
   have q852 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q853 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q689 q830 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q88 q111 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q88) 128 q308) q851 q309 q308 q261 q352 q346 q242
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q8 (@exp_pos _) q306) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q852 q165
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   let q858 := q110 + q349
   have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q858 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q360 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q96 q364 q385 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q95 _ q188)))
   have q860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 q385 _ q96 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q376 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496 _)))
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q858 _ q860
   let q862 := q360 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376 + q96)
   have q863 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q360 + (q385 + q96) + q858) (q862 + q858) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q861
   have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q862 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q349 _ q110 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q313 _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q312 _ q268)))
   have q865 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q863 q864
   let q879 := OAI.NumberTheory.HeckeWeil.Money.scale 886200 q85
   have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q793
   have q881 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q880
   let q882 := OAI.NumberTheory.HeckeWeil.Money.scale 868476 q88
   let q883 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q91
   let q884 := q882 + q883
   let q885 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q884
   have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q885 _ q881
   let q887 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q93
   let q888 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q100
   let q889 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q104
   let q890 := q888 + q889
   let q891 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q106
   let q892 := OAI.NumberTheory.HeckeWeil.Money.scale 868476 q107
   let q893 := q892 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 q116
   let q894 := q891 + q893
   let q895 := q887 + q890 + q894
   have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q895 _ q886
   let q897 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q120 + q879)
   let q898 := q706 + q879
   have q899 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 2 (q897 + q885 + q895) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q898 + q885 + q895) q82 q896
   have q900 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q91
   have q901 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q882 _ q900
   have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q901
   have q903 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q897 _ q902
   have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q895 _ q903
   let q906 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q91
   let q907 := q882 + q906
   let q908 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q907
   let q909 := q897 + q908
   have q910 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q909 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q894 q93 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q140 q887 q890 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q93)))
   have q911 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 886200 17724 q85
   have q912 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q911
   have q913 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q912
   have q914 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ q913
   let q915 := q140 + q890
   let q916 := q915 + q894
   have q917 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q914
   let q918 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q120 + OAI.NumberTheory.HeckeWeil.Money.scale 903924 q85) + q908 + q916
   have q919 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 2 (q909 + q916) q918 q85 q917
   have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 886200 q85
   have q923 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q922
   have q924 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q923
   have q925 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ q924
   have q926 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q925
   let q927 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q85
   let q928 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q120 + q927)
   let q929 := q928 + q908
   have q930 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 100 (q929 + q916) q918 q85 q926
   have q931 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q915 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q893 _ q891 q116 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q714 q892 q116
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q116)))
   have q932 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q929 _ q931
   let q936 := q892 + q714
   let q937 := q891 + q936
   have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q937 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q890 q140 q104 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q202 q889 q888 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q104)))
   have q939 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q929 _ q938
   let q940 := q140 + (q888 + q202)
   have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q940 + q937) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q908 _ q928 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q907 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 8862 _)))
   have q942 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q928 + (OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q907)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q937 _ q940 q106 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q891 q712 q936 q106 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q106)))
   have q943 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q941 q942
   have q945 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 868476 q88
   have q946 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q906 _ q945
   have q947 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q946
   have q948 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q928 _ q947
   let q949 := q712 + q936
   have q950 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q940 + q949) _ q948
   have q951 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q940 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 868476 q936 _ q712 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 868476 q892 _ q714 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 868476 868476 q107)))
   let q952 := q236 + q906
   let q953 := OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q952
   let q954 := q928 + q953
   have q955 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ q951
   let q957 := q712 + (OAI.NumberTheory.HeckeWeil.Money.scale 1736952 q107 + q714)
   have q958 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q957 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q250 _ q140 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q249 q888 q202 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q100)))
   have q959 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ q958
   have q960 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q82
   have q961 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q927 _ q960
   have q962 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q961
   have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q953 _ q962
   have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q140 + q250 + q957) _ q963
   let q965 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q82
   let q966 := q965 + q927
   let q967 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q966 + q953
   have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q967 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q957 q93 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q140 q887 q250 q93
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q93)))
   have q969 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q964 q968
   let q975 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q966
   let q976 := q887 + q250
   let q977 := q976 + q957
   let q978 := q975 + q953 + q977
   have q979 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q978 (q967 + q977) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q967 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q953 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q966 _ q765)))
   have q980 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q977 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q953 _ q975 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q952 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 36586 10000 _)))
   let q981 := OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q952
   let q982 := q975 + q981
   have q983 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q978 (q982 + q977) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q980
   have q985 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q976 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 868476 q936 _ q712 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 868476 q892 _ q714 q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 868476 868476 q107)))
   have q986 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q982 _ q985
   have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 868476 q85
   have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q965 _ q987
   have q989 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q988
   have q990 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q981 _ q989
   have q991 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q976 + q949) _ q990
   have q993 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q712 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q714 q892 q116 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q116))
   have q994 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q976 _ q993
   have q995 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q965 + q879) + q981) _ q994
   have q996 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q82
   have q997 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q996
   have q998 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q997
   have q999 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q981 _ q998
   let q1000 := q712 + q893
   let q1001 := q976 + q1000
   have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1001 _ q999
   have q1006 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q900
   have q1007 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1006
   let q1008 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q898
   have q1009 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1007
   have q1010 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1001 _ q1009
   have q1011 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1000 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q250 _ q887 q104 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q202 q889 q249 q104
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q104)))
   have q1012 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1008 + (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q236 + q883))) _ q1011
   have q1014 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q883 _ q945
   have q1015 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1014
   have q1016 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1015
   let q1017 := q887 + (q249 + q889)
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1017 + q1000) _ q1016
   have q1021 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q106
   have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q893 _ q1021
   have q1023 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1017 _ q1022
   let q1024 := q1008 + (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q884)
   have q1025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1024 _ q1023
   have q1026 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46586 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q884 _ q1026
   have q1028 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1027
   let q1029 := q1017 + q894
   have q1030 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1029 _ q1028
   let q1031 := q1008 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q884)
   have q1032 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 1 (q1024 + q1029) (q1031 + q1029) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1030
   have q1033 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q894 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q890 q887 q100 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q249 q888 q889 q100
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q100)))
   have q1034 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1031 _ q1033
   have q1035 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1032 q1034
   have q1037 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q895 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q885 _ q1008 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q884 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q1038 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q1008 + q885 + q895) (q1031 + q895) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1037
   have q1046 := fun (q866 : q91 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q82) (q867 : q93 = q437) (q868 : q116 = q438) (q869 : q104 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q106) (q870 : q107 = q88)
     (q871 : q100 = q439) (q872 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q873 : q107 ≤ q85) (q874 : q116 ≤ q82)
     (q875 : q91 < q104) (q876 : 0 < q88) (q877 : q106 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q100) =>
     have q905 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q899 q904 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q866) :); have q920 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q867 :);
     have q921 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q910 q919 q920 :); have q933 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q930 q932 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q868) :);
     have q934 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q921 q933 :); have q935 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q905 q934 :); have q944 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q939 q943
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q104 _ q869) :); have q956 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q950 q955 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q870) :);
     have q970 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q871 :); have q971 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q959 q969 q970 :); have q972 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q956 q971 :);
     have q973 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q944 q972 :); have q974 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q935 q973 :); have q984 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q979 q983 q872 :);
     have q992 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q986 q991 q873 :); have q1003 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q995 q1002 q874 :);
     have q1004 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q992 q1003 :); have q1005 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q984 q1004 :);
     have q1013 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1010 q1012 q875 :); have q1019 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 868476 _) q1018 q876 :);
     have q1020 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1013 q1019 :); have q1036 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1025 q1035 q877 :); have q1044 := (fun (q878 : OAI.NumberTheory.HeckeWeil.Money.scale 4
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1039 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1038 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q895 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q1008 _ q885 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q898 _ q765))) q878 :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1036 q1039 :);
     have q1041 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1020 q1040 :); have q1042 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1005 q1041 :); have q1043 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q974 q1042 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1043 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1044 :)
   let q1050 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376 + q96
   let q1051 := q125 + q1050
   have q1052 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1051 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q110 q111
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q113 _ q117 q111 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q112 q312 _ q111 q280)))
   have q1053 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1052 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q1051 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q125 q360 q1050 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q124 q359 q86 _ q663)))
   let q1054 := q110 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q312 + q117)
   have q1055 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1054 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 75482795759870253719299608918944551738015744 _ q1050 q360 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q96 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q376 _ q669)))
   let q1056 := q862 + q1054
   have q1057 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q1056 (q360 + q1050 + q1054) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1055
   have q1058 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1057
   have q1059 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1053 q1058
   have q1060 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q1051 + q118) q1056 q441 q1059
   have q1061 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q90 q96 q88 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q376 q89 _ q88
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 416845899478149617742633894103916059033599999999999999999999999999999999999999999999999999999999996285236082210521866524743789303541648316168507 1733 q88)))
   have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q1061
   have q1063 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1060 q1062 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q88 q111 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q88) 128 q308)
   have q1069 := fun (q81 : ¬2 * (1 + ParamV.X u ^ 2 * ParamV.P u) ≤ ParamV.P u ^ 2) => have q222 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q221 q81 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q222 :);
     have q224 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q208 q223 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q224 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q225 :);
     have q227 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q207 q226 :); have q265 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q227 q264 :); have q266 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q197 q265 :);
     have q267 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q183 q266 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q366 q223 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q362 q365 q367 :);
     have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q368 q372 :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q399 q224 :); have q854 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q435 q853 q400 :);
     have q855 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q427 q428 q854 :); have q856 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q391 _ q404 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q99 q100
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q99) 1) q400 q855 :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q378 q390 q856 :); have q1047 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1046 q131
     (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 2) q165 q225 q242 q261 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q346 q352 q367 q308 q856 :); have q1048 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q655 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1047 :);
     have q1049 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q859 q865 q1048 :); have q1064 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1049 q1063 :);
     have q1065 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q857 q1064 :); have q1066 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q373 q1065 :); have q1067 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q356 q1066 :);
     have q1068 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q267 q1067 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1068 :)
   have q1070 := Eq.mpr (id q80) (Classical.byContradiction q1069)
   have q1071 := le_imp_le_of_le_of_le q74 (@le_refl ℝ instPreorder (ParamV.P u ^ 2)) q1070
   have q1072 := le_imp_le_of_le_of_le q67 (@le_refl ℝ instPreorder (ParamV.P u ^ 2)) q1071
   have q1073 := Eq.mpr (id q57) (Eq.mpr (id q59) (Eq.mpr (id q62) q1072))
   exact LE.le.trans q1 (Eq.mpr (id q56) q1073))

/-- The division operation allowed for ordinary requests. -/
def CanDivide (_ : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) : Prop :=
  ∀ (L : Amb) [NumberField L], F ≤ L → RootBudget S u p L →
    ∀ b : X, X.Rat L b →
    ∃ (H : Amb) (_ : NumberField H) (b' : X), L ≤ H ∧ EndBudget S u p H ∧
      X.Rat H b' ∧ u.D • b' = b

variable [NNData]

set_option maxHeartbeats 4000000 in
theorem Origin.output
    (h : Origin S u p T K a)
    (roots : Roots d S u) (div : CanDivide d S u p)
    (hd : u.dim = X.g) (hp : u.P ≤ log p.val) (hp' : log p.val ≤ 2 * u.P)
    (hs : ∀ e : Pad p, X.slack (.fin e) = 1) (hu : ¬ p.val ∣ u.D)
    (ordinary : X.sec 1 (ell u) ≤ Submodule.span ℂ
      (family u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) u.P))
    (switches : ∀ τ : X, u.D • τ = 0 →
      X.sec 1 (ell u) ≤ Submodule.span ℂ
        (family u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) 1)) :
    Output S u p T := by
  have unit (e : Pad p) := (World.v_nat_unit e _).mpr hu
  (suffices q0 : 1 ≤ ParamV.P u → Output S u p T from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 : ℝ := Nat.cast (Param.r u.base)
      let q3 := log q2
      have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3
      let q5 : ℝ := Nat.cast u.base.t
      let q6 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5
      let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q6
      have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q4
      let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (ParamV.P u))
      have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q8
      let q11 := log (q2 ^ 100)
      let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
      let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11 + q12
      let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + q13
      have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q10
      let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
      let q17 := q9 + (q16 + q7)
      let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
      let q19 := q18 + q7
      have q20 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q17 + q14) (q9 + q19 + q14) q3 q15
      have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
      have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q21
      have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q22
      have q24 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 100
      have q25 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q23 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q24)
      have q26 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
      have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log 1)
      let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11
      let q29 := q28 + q12
      have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q27
      have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q30
      let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q29
      have q33 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q17 + q32)
      have q34 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q33 q26
      have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q6
      let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
      have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight 100 q36 q7 q16 q6 q35
      have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q37
      have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q38
      have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
      have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q40
      have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q41
      have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q9 + (q16 + q36)) _ q42
      have q44 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q45 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have q46 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q44 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q45)
      have q47 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q43 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q46)
      have q48 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q34 q47
      have q49 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q25 q48
      have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q5 q45
      have q51 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)))
      have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q52
      have q54 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q53 (Param.r_eq u.base)
      have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q50 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54)
      have q56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q32 q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q9 q3
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q16 q18 q36 q3 q4))) q55
      have q57 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q50 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54)
      have q58 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q57
      have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have q60 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q59 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 99))
      have q61 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have q62 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q60 q61
      have q63 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q62 (@And.left _ _ (@ParamV.P_bounds u))
      have q64 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q58 q63
      have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q21
      let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q13
      let q67 := q18 + q36
      let q68 := q9 + q67
      have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q66 q32 q68 q11 q65
      have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (ParamV.P u))
      have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q70
      have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u)) + q67) q66 (log (ParamV.P u)) q71
      have q73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q72 q64
      have q74 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q56 q73
      have q84 := fun (q75 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q76 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q78 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q75 :); have q79 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q76 :); have q82 := (fun (q77 : log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q80 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q79 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q77) :);
        have q81 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q78 q80 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q81 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q82 :)
      have q85 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q84 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have q88 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q89 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q89 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q87 q90
      have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q91 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q86 q92
      have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q93
      have q95 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q94 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
      have q96 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q95 (Param.t_big u.base)
      have q97 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q96
      have q98 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q85 q97
      have q99 := OAI.NumberTheory.HeckeWeil.Money.payZero 100 (q68 + q14)
      have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q35
      have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight 100 q67 q19 q9 q6 q100
      have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q68 (q9 + q19) q14 q6 q101
      have q103 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q99 q102 q98
      have q107 := fun (q1 : ¬1 ≤ ParamV.P u) => have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _ q72 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q66 q14 q68 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q13 _ q27)) (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q58 q63) (@OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1))) q103 :);
        have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q74 q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q49 q105 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q106 :)
      exact q0 (Classical.byContradiction q107)); intro lo)
  constructor
  · obtain ⟨L, nL, b, hkl, hb, bud, ht, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ h.marks_one _ lo le_rfl ordinary
        (1 - (u.P^200)⁻¹) (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := log (ParamV.P u)
                               have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q2
                               let q4 : ℝ := Nat.cast (Param.r u.base)
                               let q5 := log q4
                               let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q5
                               have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q3
                               let q8 : ℝ := Nat.cast u.base.t
                               let q9 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q8
                               let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q9
                               let q11 := q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)
                               have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q7
                               let q13 := log (ParamV.P u ^ 200)
                               let q14 := (ParamV.P u ^ 200)⁻¹
                               let q15 := log q14
                               let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8))
                               let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q4 ^ 100)) + q16
                               let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q13 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q15 + q17
                               have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q12
                               let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q6
                               let q21 := q20 + q11
                               let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q2 + q6
                               let q23 := q22 + q11
                               have q24 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200 (q21 + q18) (q23 + q18) q2 q19
                               have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)
                               have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q25
                               have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q26
                               have q28 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200
                               have q29 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q24 q27 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q28)
                               have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q13) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q15)
                               have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q30
                               have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q31
                               have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13)
                               have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q33
                               have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q34
                               have q36 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q35
                               have q37 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv (ParamV.P u ^ 200))
                               have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q36 q37
                               have q39 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q29 q38
                               let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q13 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q15
                               let q41 := q40 + q17
                               have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 _ q20 q11 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ q6 _ q5
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q5)))
                               let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
                               let q44 := q43 + q11
                               have q45 := OAI.NumberTheory.HeckeWeil.Money.payScale 200 100 (q44 + q41) (q21 + q41) q5 q42
                               have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q17 _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ _ q16 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 _)))
                               have q47 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100
                               have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q47)
                               let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 400 (log (q4 ^ 100))
                               let q50 := q40 + (q49 + q16)
                               have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q11 _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q10 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
                               have q52 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                               have q53 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q51 q52
                               have q54 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q53
                               have q55 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q39 q54
                               have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q9
                               have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q9) q10 (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) q9 q56
                               have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q57
                               have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q58
                               have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8))
                               have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q60
                               have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q61
                               let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)
                               have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q43 + q63) _ q62
                               have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                               have q67 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q65 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q66)
                               have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q59 q64 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q67)
                               have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q5
                               have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ q69
                               have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q70
                               have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q71
                               have q73 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q8 q66
                               have q74 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                               have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q74 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)))
                               have q76 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q75
                               have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q76 (Param.r_eq u.base)
                               have q78 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q73 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77)
                               have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q72 q78
                               have q80 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q68 q79
                               have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q20 + q63) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q17 _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ q49 q16 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 _)))
                               have q82 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q73 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77)
                               have q83 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q82
                               have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                               have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q84 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99))
                               have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                               have q87 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q85 q86
                               have q88 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q87 (@And.left _ _ (@ParamV.P_bounds u))
                               have q89 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q83 q88
                               have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ _ q41 q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 q20 q22 q63 q2 q7)) q89
                               have q100 := fun (q91 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                 (q92 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                 have q94 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q91 :); have q95 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q92 :); have q98 := (fun (q93 : log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q96 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q95 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q93) :);
                                 have q97 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q94 q96 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q97 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q98 :)
                               have q101 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q100 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                               have q102 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                               have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                               have q104 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q105 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                               have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q105 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q103 q106
                               have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q107 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                               have q109 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q102 q108
                               have q110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q109
                               have q111 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q110 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                               have q112 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q111 (Param.t_big u.base)
                               have q113 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q112
                               have q114 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q101 q113
                               have q115 := OAI.NumberTheory.HeckeWeil.Money.payZero 20000 (q22 + q63 + q41)
                               have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q57
                               have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q116
                               have q118 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q115 q117 q114
                               have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
                               have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q119
                               have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q11 (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) q22 (log 1) q120
                               have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q121
                               have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q40 _ q17 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q15
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q15)))
                               have q124 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q14
                               let q126 := -q14
                               let q128 := 1 + q126
                               have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)
                               let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q128
                               let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q126 + q132
                               have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q131
                               have q135 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q134
                               let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q14
                               have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
                               have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q138
                               have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q126
                               have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q140
                               have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q133 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q126 + q132) (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q137) q126 q141
                               have q143 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q139 q142
                               have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q128
                               have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q126) _ q146
                               let q148 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q137
                               have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q147
                               have q150 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q148 + q133)
                               have q156 := fun (q125 : q126 = q126) (q127 : q128 = q128) (q129 : q128 < 0) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q135 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q133 _ _ q126
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q132 q126 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q126))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q125) :);
                                 have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q143 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q133 _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q132 _ _ q128
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q128))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q127) :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q144 :);
                                 have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q149 q150 q129 :); have q154 := (fun (q130 : q14 < 1) => have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q151
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q14 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q148 q133 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q137 _ q14
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q133 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1))) q130) :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q145 q152 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q153 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q154 :)
                               have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q126
                               have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q128
                               have q159 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub 1 ((ParamV.P u ^ 200)⁻¹)
                               have q160 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 200
                               have q161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
                               have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q86 q161
                               have q163 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199
                               have q164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q162 q163
                               have q165 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q160 q164
                               have q166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q165
                               have q167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q166
                               have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q167
                               have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q159 q168
                               have q170 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q169
                               have q180 := fun (q1 : ¬0 ≤ 1 - (ParamV.P u ^ 200)⁻¹) => have q171 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q170 q1 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q171 :);
                                 have q173 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q156 q157 q158 q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q124 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q173 :); have q175 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q123 q174 :);
                                 have q176 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q118 q175 :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q90 q176 :);
                                 have q178 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q80 q177 :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q55 q178 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q179 :)
                               exact Classical.byContradiction q180)) (by rw [← hd]; exact ordinary_fraction u le_rfl)
    obtain ⟨H, nH, b', hl, bud', hb', rfl⟩ := div L (h.le.trans hkl) bud b hb
    exact ⟨H, nH, a+b', h.fine (hkl.trans hl) hb' bud',
      ordinary_height h (hb'.mono (le_alg H)) ht,
      ((ho ()).mono hl).imp le_rfl (fun e => ordinary_offset (hs e) (unit e))⟩
  · intro τ ht
    have sep : ∀ e : Pad p, ∀ x y : X,
        u.D • x = u.D • y → x ≠ y → X.chord (.fin e) x y = 1 :=
      fun e _ _ he hne => X.torsion_sep (hs e) (unit e) hne he
    have := pair_nonempty τ
    obtain ⟨L, nL, b, hkl, hb, bud, htb, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ (h.marks_pair ht sep) _ le_rfl lo (switches τ ht)
        _ u.f_pos.le (by rw [← hd]; exact switch_fraction u)
    have freq (t : X) (hm : t ∈ pair τ) : Often L u.f
        (fun e : Pad p => X.chord (.fin e) (a+b) (T.ctr e + t) < 1) := by
      refine (ho ⟨t,hm⟩).imp le_rfl (fun e he => ?_)
      rw [show T.ctr e + t = a + (anchor T a e + t) by unfold anchor; abel,
        X.chord_add_left (hs e)]
      exact he
    refine ⟨L, nL, a+b, h.fine hkl hb (after_root bud), ?_, ?_, freq τ (by simp)⟩
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4 _
       have q1 := @AV.height_add_le qi2 _ qi4 qi3 _ _ (@alg _ _ d _ _ _ _ _ qi1 _ h) (PV.Rat.mono hb (@le_alg _ nL))
       have q2 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
       have q3 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
       have q4 := @add_le_add _ _ _ q3 (@covariant_swap_add_of_covariant_add _ _ _ q3) _ _ _ _ (@height _ _ d _ _ _ _ _ qi1 _ h) (@le_refl ℝ instPreorder (AV.height X b))
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q6 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q2 q4 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
       let q8 : ℝ := Nat.cast (ParamV.D u)
       let q9 : ℝ := Nat.cast (Param.r u.base)
       let q10 := log q9
       have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 q10
       have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q11
       have q13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q12
       let q14 : ℝ := Nat.cast u.base.t
       let q15 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q14
       let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q15
       let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q16
       let q18 := log (q9 ^ 20)
       let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q18
       let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q19
       let q21 := q17 + q20
       have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q13
       let q23 := q9 ^ 2
       let q24 := log q23
       let q25 := q8 ^ 2
       let q26 := q25⁻¹
       let q27 := q26 + q23
       let q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q27
       let q29 := log q28
       let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29
       let q31 := log q27
       let q32 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q14)
       let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q32
       let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31 + q33
       let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24 + q30 + q34
       let q36 := log q15
       let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q36
       let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q37
       let q39 := log q14
       let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q39
       let q41 := q40 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q42 := q38 + q41
       let q43 := q35 + q42
       have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q22
       let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
       let q46 := q45 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q46
       let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q48
       have q50 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 20 (q47 + q21 + q43)
         (q49 + q21 + q43) q10 q44
       have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q20 _ q17 q18
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19 _ _ q18
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q18)))
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q51
       have q53 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 20)
       have q54 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q50 q52 q53
       have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q34 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q30 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24)))
       let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q18
       let q57 := q17 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q56)
       let q58 := q47 + q57
       have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q55
       have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q10
       have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q60
       have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q61
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q62
       let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
       let q65 := q64 + q30
       let q66 := q65 + q34
       let q67 := q66 + q42
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q63
       let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q10
       let q70 := q69 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q70 + q57 + q67
       have q72 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2 (q58 + q67) q71 q10 q68
       have q73 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 2)
       have q74 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q59 q72 q73
       have q75 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q54 q74
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q76
       have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q78
       let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q70
       let q81 := q80 + q57
       let q82 := q81 + q67
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q82 q71 1 q79
       have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q84
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q85
       have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q86
       have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q87
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q82
         (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (q69 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q57 + q67)
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q88
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q89 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
         (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q41 _ q38 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q91
       have q93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q88 q92 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
       have q94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q93
       have q95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q75 q94
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q96
       have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q97
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q98
       let q100 := q38 + (q40 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
       have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q66 + q100) _ q99
       have q102 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q101 q102
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q65 q34 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q30 q64 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29)))
       let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q56
       have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q80 + (q17 + q105)) _ q104
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17 _ q105 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q16 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _)))
       let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
       let q109 := q64 + q108
       have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q109 + q34 + q100) _ q107
       have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q34 _ q109 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q33 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31)))
       have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q16 + q105)) _ q111
       have q113 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q110 q112
       have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q115 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 2
       have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q114
       have q117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 1
       have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q116 q117
       have q119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q115 q118
       have q120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q119
       have q121 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 2
       have q122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q121 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q23
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q114) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q9 1))
       have q123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q122 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
       have q124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1 q23
       have q125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q123 q124
       have q126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q120 q125
       have q127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q114 q126
       have q128 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 20
       have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 20)))) _ q128 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q9 19))
       have q130 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q127 q129
       have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q15
       have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q138
       have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q105 _ q139
       have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q140
       let q142 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31
       let q143 := q142 + q33
       let q144 := q109 + q143
       have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q144 + q100) _ q141
       have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q143 _ q109 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q33 _ q142 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q32)))
       let q147 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q15
       let q148 := q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q105)
       have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q146
       have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q151 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q152 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q150 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q151)
       have q153 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q149 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q152)
       have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q154
       let q156 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q39
       let q157 := q156 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q155
       let q159 := q109 + (q142 + OAI.NumberTheory.HeckeWeil.Money.scale 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680 q32)
       have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q158
       have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q160
       have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q39
       have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q162
       have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q163
       have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q164
       have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q165
       have q167 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q161 q166
       have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q36
       have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q168
       have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q169
       have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q170
       have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q171
       have q182 := fun (q173 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q174 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q176 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q173 :);
         have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q174 :); have q180 := (fun (q175 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q178 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q177
         (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q175) :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q176 q178 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q179 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q180 :)
       have q183 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q182 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q184 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
       have q185 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
       have q186 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q187 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
       have q188 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q187 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
       have q189 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q185 q188
       have q190 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q189 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
       have q191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q184 q190
       have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
       have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q192 q193
       have q195 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q194 (Param.t_big u.base)
       have q196 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q195
       have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q183 q196
       have q198 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q197
       have q199 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q172 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198)
       have q200 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q153 q199
       have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q203
       have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q105 _ q204
       have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q205
       let q207 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q36
       let q208 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q207
       let q209 := q159 + (q208 + q157)
       have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q209 _ q206
       let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147
       let q212 := q211 + q105
       let q213 := q80 + q212 + q209
       have q214 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q213 (q148 + q209) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q210
       have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q209 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q80 _ q212 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q70 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
       let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q70 + q212
       have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q213 (q216 + q209) 1 q215
       have q218 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q214 q217 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q219
       have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q208 _ q220
       have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q221
       have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q222
       have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q159 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q41 q208 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q156 q40 _ q39 q162)))
       have q225 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q223 q224 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q14 (@exp_pos _) q195)
       have q226 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q218 q225
       let q227 := q208 + q41
       have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q143 _ q109 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q33 _ q142 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q32)))
       have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q228
       have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527459840 q10
       have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q230
       have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q231
       have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q232
       let q234 := q144 + q227
       have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q233
       have q236 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q14 q151
       have q237 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
       have q238 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q237 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q14 q14 q114 q193))
       have q239 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q238
       have q240 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q239 (Param.r_eq u.base)
       have q241 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q236 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q240)
       have q242 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q229 q235 q241
       let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q48
       have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q105 q211 q18
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19 q56 _ q18
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q18)))
       have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q244
       have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29
       have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q64 _ q246
       have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q143 _ q247
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q248
       let q250 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q19
       have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q243 + (q211 + q250)) _ q249
       have q252 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q236 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q240)
       have q253 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q252
       have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 q211 _ q250 q15
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 q147 _ _ q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 q15)))
       have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q65 + q143 + q227) _ q258
       have q260 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 _) q259 q197
       have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q142 q33 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31))
       have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _ q261
       let q263 := OAI.NumberTheory.HeckeWeil.Money.scale 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 q15
       let q264 := q243 + (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q263 + q250)
       have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q262
       have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q266
       have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q267
       have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q268
       let q270 := q66 + q227
       have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q269
       let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q263
       let q273 := q243 + (q272 + q250)
       have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q264 + q270) (q273 + q270) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q271
       have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q227 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q65 _ q34 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q64 _ q30 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24)))
       have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q273 _ q275
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q274 q276
       have q278 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q27
       have q281 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q27
       have q286 := fun (q279 : 0 < q28) => have q284 := (fun (q280 : q27 ≤ 0) => have q282 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q281 q280 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q282 q279 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q284 :)
       let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q26
       let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q23
       let q293 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q27
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q292 + q293) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q26)
       have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q23)
       let q296 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q23 + q293
       have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight 2 (q292 + q293) q296 (OAI.NumberTheory.HeckeWeil.Money.scale 4 q26) q23 q295
       have q298 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q294 q297
       have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q296 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q26)
       have q302 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q290 + q296) (OAI.NumberTheory.HeckeWeil.Money.scale 4 q26 + q296) q26 q301
       have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q23) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27)
       have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q303
       have q311 := fun (q288 : q27 = q27) (q289 : q290 < q27) => have q299 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q288 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q290 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q292 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q27))) q298 q299 :);
         have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q302 q304 q289 :); have q309 := (fun (q291 : q292 ≤ q27) => have q306 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q290 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q292 _ _ q23 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q23))))
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q290 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q292 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q27))) q291 :);
         have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q305 q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q300 q307 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q308 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q309 :)
       have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q27
       let q314 := log q26
       let q315 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q314
       have q321 := fun (q313 : q315 < q31) (q316 : 0 < q27) => have q319 := (fun (q317 : q27 ≤ q290) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q27 q31 q278 _ q290 q315
         (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q26 q314 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q26) 1) q316 q317) q313 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q319 :)
       let q323 := log q25
       let q324 := log q8
       let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q10
       let q326 := log (ParamV.P u ^ 200000000)
       let q327 := log (ParamV.P u)
       let q328 := log (q9 ^ 100)
       let q330 := q36 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q324
       let q352 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q323
       have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q351
       have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q353
       let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q15
       let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q355
       have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q354
       let q358 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q327
       let q359 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q358
       let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q361 := q359 + q360
       have q362 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q357
       let q363 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q314
       let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q24
       let q365 := q363 + q364
       let q366 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q32
       let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q326 + q366
       let q368 := q142 + q367
       let q369 := q365 + q368
       let q370 := q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q328 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
       let q371 := q38 + q370
       let q372 := q369 + q371
       have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q372 _ q362
       let q374 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q324
       let q375 := q352 + q374
       let q376 := q356 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q375)
       let q377 := q361 + q376
       let q378 := q352 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q324
       let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q378
       let q380 := q361 + (q356 + q379)
       have q381 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2 (q377 + q372)
         (q380 + q372) q324 q373
       have q382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q352 _ q374 q323
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q323))
       have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q382
       have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q383
       have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q372 _ q384
       have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q365 q368 q314
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q363 q364 q314
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q314)))
       have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q361 + (q356 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q323 + q374)))) _ q387
       have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _ q360 q359 q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _ _ _ q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400000000000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q10)))
       let q393 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q314
       let q394 := q393 + q364 + q368 + q371
       have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q394 _ q392
       let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400000000000 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       let q397 := q359 + q396 + q376
       have q398 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2 (q397 + q394)
         (q377 + q394) q10 q395
       have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q368 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q364 _ q393 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q24)))
       have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q399
       have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 _ q359 q396 q327
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 _ q358 _ q327
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q327)))
       let q403 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q24
       let q404 := q393 + q403
       let q405 := q404 + q368
       let q406 := q405 + q371
       have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q406 _ q402
       let q408 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q327
       let q409 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q408
       let q410 := q409 + q396 + q376
       have q411 := OAI.NumberTheory.HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 200000000 (q410 + q406)
         (q397 + q406) q327 q407
       have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q367 _ q142 q326
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _ _ q366 q326
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q326)))
       have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _ q412
       have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q413
       have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400000000000 q10
       have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q416
       have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q409 _ q417
       have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q418
       let q420 := OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040 q326
       let q421 := q404 + (q142 + (q420 + q366))
       let q422 := q421 + q371
       have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q422 _ q419
       let q424 := q409 + q46 + q376
       have q425 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 100 (q424 + q422)
         (q410 + q422) q10 q423
       have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q328
       have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q426
       have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q427
       have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q428
       have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ q429
       have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q424 _ q430
       let q436 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000000 q328
       let q437 := q40 + (q436 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
       let q438 := q421 + (q38 + q437)
       have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q438 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q376 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q409 q46 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q408 _ q76)))
       let q440 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q408
       let q441 := q440 + q46
       let q442 := q441 + q376
       let q443 := q442 + q438
       have q444 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q443 (q424 + q438) 1 q439
       have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q438 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q441 _ q376 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q46 _ q440 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q45 _ q84)))
       have q446 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q443 (q440 + (q45 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q376 + q438)
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q445
       have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q421 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q437 _ q38 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q436 _ q219)))
       have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q448
       let q452 := q436 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q453 := q38 + (q40 + q452)
       let q454 := q421 + q453
       have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q376 _ q441 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q375 _ q96)))
       have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q15
       have q458 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q457
       let q459 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q375
       have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q458
       have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q460
       have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q461
       have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 _ _ q142 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q366 _ q420 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q32)))
       have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q453 _ q463
       let q465 := q441 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q459)
       have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ q464
       let q468 := q404 + (q142 + (q420 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733875905163618843061209873883655176821145599999999999999999999999999999999999999999999999993935079317591483543894318175722087898418526240678871040 q32))
       have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q468 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q156 q40 q452 q39 q162))
       have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ q469
       have q471 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q465 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q38 _ _ q155))) q470
       have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q477
       have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q478
       have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q479
       let q481 := q468 + (q208 + (q156 + q452))
       have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q481 _ q480
       let q483 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147
       let q484 := q483 + q459
       let q485 := q441 + q484 + q481
       have q486 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q485 (q465 + q481) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q482
       have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q440 _ q46 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q408 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
       have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q481 _ q487
       let q489 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q408
       let q490 := q489 + q46 + q484
       have q491 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q485 (q490 + q481) 1 q488
       have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q436 _ q219)
       have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q208 _ q493
       have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q468 _ q494
       have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ q495
       have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q468 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q437 q208 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q156 q40 _ q39 q162)))
       have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q10
       have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q500
       have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q489 _ q501
       have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q502
       have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q421 + (q208 + q437)) _ q503
       have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q489 _ q360 q327
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q408 q358 _ q327
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q327)))
       let q507 := q208 + q370
       have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q421 + q507) _ q506
       let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q358 + q360
       have q511 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q459 _ q483 q324
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q375 q378 _ q324 q353))
       let q512 := q405 + q507
       have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q512 _ q511
       have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339433787 q15
       have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q518
       let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q378
       have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q519
       have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q521
       have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q512 _ q522
       have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q507 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q368 q404 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q142 q367 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31)))
       let q526 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339433787 q15
       let q527 := q510 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q526 + q520)
       have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q527 _ q525
       have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q526 _ q529
       have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q530
       have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q531
       let q533 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q31
       let q534 := q533 + q367
       let q535 := q404 + q534 + q507
       have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q535 _ q532
       let q537 := q510 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q526 + q520)
       have q538 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q527 + q535) (q537 + q535) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q536
       have q539 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q314
       have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q403 _ q539
       have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q404 (q363 + q403) q534 q314 q540
       have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q507 _ q541
       have q543 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q542
       have q544 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q538 q543
       have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q24
       have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q363 _ q547
       have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365 (q363 + q403) q534 q24 q548
       have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q507 _ q549
       have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q550
       have q552 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31
       have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q552
       have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q553
       have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (q365 + q534) q369 q507 q31 q554
       have q556 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ q555
       let q558 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q526 + q520
       have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q558 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q359 _ q360 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q358 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       let q560 := q369 + q507
       have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q560 _ q559
       have q562 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q36
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q507 q369 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q208 q370 q36 q169))) q561
       have q563 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q526 _ q563
       have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q564
       have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q565
       have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q560 _ q566
       let q568 := q537 + q560
       have q569 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q568 (q510 + q558 + q560) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q567
       have q570 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q569
       have q571 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q562 q570
       let q572 := q361 + q558
       let q573 := q369 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q37 + q370)
       have q574 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q572 + q573) q568 q330 q571
       have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339433787 1733 q15
       have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q575
       have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q520 _ q576
       have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q577
       have q579 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q573 _ q578
       let q581 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q355
       have q582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q581 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q378 _ q96)
       have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q582
       have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q573 _ q583
       have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q585
       have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q379 _ q586
       have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q587
       have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q573 _ q588
       have q590 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q361 + (q581 + q379) + q573) (q380 + q573) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q589
       have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q380 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q371 q369 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q38 q370 _ q155))
       have q592 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q590 q591
       have q593 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q594 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q593 2
       have q605 := fun (q322 : q323 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q324 → q314 = -q323 → q24 = q325 → q326 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q327 → q328 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q10 → q32 = q15 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q32 ≤ q10 → q328 ≤ q327 → q326 ≤ q324 → 0 < q15 → q31 ≤ q315 → q24 < q31 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q329 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q330 ≤ q15) (q331 : q24 < q31) (q332 : q36 = log (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q39) (q333 : 0 < q15) (q334 : q326 ≤ q324) (q335 : q328 ≤ q327) (q336 : q32 ≤ q10) (q337 : q32 = q15) (q338 : log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q39) (q339 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q340 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q341 : log 1 = 0) (q342 : log (rexp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (q343 : OAI.NumberTheory.HeckeWeil.Money.scale 1
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
         (q344 : q328 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q10) (q345 : q326 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q327) (q346 : q24 = q325) (q347 : q314 = -q323)
         (q348 : q323 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q324) (q349 : @LT.lt ℝ _ 0 1) => have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q385 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q348) :);
         have q389 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q347 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388
         (@OAI.NumberTheory.HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q323
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q377 _ _ q323 q384)) q389 :);
         have q391 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q386 q390 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q398 q400 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q346) :);
         have q415 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q411 q414 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q345) :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q425 q431
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q344) :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q415 q432 :); have q434 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q401 q433 :);
         have q435 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q391 q434 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q446 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q343) :);
         have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q445 q449 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q342) :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q447 q450 :);
         have q456 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q455 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q341) :);
         have q467 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q466 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q337) :); have q472 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q471
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q465 q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q468 q36
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q208 _ q36 q169))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q36 _ q332) :);
         have q473 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q467 q472 :); have q474 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q456 q473 :); have q475 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q451 q474 :);
         have q476 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q435 q475 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q486 q491 q339 :);
         have q498 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q496 q497 q338 :); have q499 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q492 q498 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 _ _ q490 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339435520 q421 q468 _ q32 q463)) q504 q336 :);
         have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 _ _ _ q328
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 _ _ q421 q328
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000000000 q370 q437 q208 q328 q428))) q508 q335 :);
         have q514 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _ _ _ q326
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q405 q421 q507 q326 q412)) q513 q334 :);
         have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q509 q514 :); have q516 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q505 q515 :); have q517 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q499 q516 :);
         have q524 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 340282366937952581809421530604936941827588410572799999999999999999999999999999999999999999999999996967539658795741771947159087861043949209263120339433787 _) q523 q333 :);
         have q557 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q551 q556 q331 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q574 q579 q329 :); have q603 := (fun (q350 : q31 ≤ q315) =>
         have q545 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q528 q544 q350 :); have q546 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q524 q545 :);
         have q595 := (q322 q348 q347 q346 q345 q344 q337 q340 q336 q335 q334 q333 q350 q331 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
         (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q594 q349 q595 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q592 q596 :);
         have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q580 q597 :); have q599 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q557 q598 :); have q600 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q546 q599 :);
         have q601 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q517 q600 :); have q602 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q476 q601 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q602 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q603 :)
       have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35448 q324
       let q621 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q24
       let q622 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q314 + q621
       have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q620
       let q624 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q31
       let q625 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q326
       let q626 := OAI.NumberTheory.HeckeWeil.Money.scale 708960000035448 q32
       let q627 := q626 + OAI.NumberTheory.HeckeWeil.Money.scale 7089600000000 q328
       let q628 := q624 + q625 + q627
       have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q628 _ q623
       let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 7089600000000 q327
       let q631 := q630 + OAI.NumberTheory.HeckeWeil.Money.scale 708960000035448 q10
       let q632 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q631
       let q633 := OAI.NumberTheory.HeckeWeil.Money.scale 708960000035448 q15
       let q634 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q323
       let q635 := q633 + q634
       let q636 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635
       let q637 := q632 + q636
       have q638 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q629
       let q639 := q374 + q622 + q628
       let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q324
       let q641 := q640 + q622
       let q642 := q641 + q628
       have q643 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 2 (q637 + q639) (q637 + q642) q324 q638
       have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q323
       have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q633 _ q644
       have q646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q645
       have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ q646
       have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q639 _ q647
       have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q628 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q622 q374 q314 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q393 _ q621 q314
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q314)))
       have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q632 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q633 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q323))) _ q650
       have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 708960000000000 35448 q10
       have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q654
       have q656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q655
       have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q636 _ q656
       let q658 := q374 + (q393 + q621) + q628
       have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q658 _ q657
       let q660 := OAI.NumberTheory.HeckeWeil.Money.scale 708960000000000 q10
       let q661 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q630 + q660) + q636
       have q662 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 2 (q661 + q658) (q637 + q658) q10 q659
       have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q628 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q374 q24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q621 _ q393 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q24)))
       have q664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q663
       have q668 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7089600000000 q327
       have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q660 _ q668
       have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight 7089600000000 (q408 + q660) (q630 + q660) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) q327 q669
       have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q636 _ q670
       let q672 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q24
       let q673 := q393 + q672
       let q674 := q374 + q673
       let q675 := q674 + q628
       have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q675 _ q671
       let q677 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q408 + q660) + q636
       have q678 := OAI.NumberTheory.HeckeWeil.Money.payScale 35448 200000000 (q677 + q675) (q661 + q675) q327 q676
       have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q674 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35448 _ _ q627 q326 (@OAI.NumberTheory.HeckeWeil.Money.payRight 35448 q625 _ q624 q326
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 35448 35448 q326)))
       have q680 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q679
       have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 708960000000000 q10
       have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q408 _ q682
       have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q683
       have q685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q636 _ q684
       let q686 := q624 + OAI.NumberTheory.HeckeWeil.Money.scale 70896 q326
       let q687 := q674 + (q686 + q627)
       have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q687 _ q685
       let q689 := q408 + q45
       let q690 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q689
       let q691 := q690 + q636
       have q692 := OAI.NumberTheory.HeckeWeil.Money.payScale 7089600000000 100 (q691 + q687) (q677 + q687) q10 q688
       have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q674 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7089600000000 q627 _ q686 q328 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7089600000000 _ _ q626 q328
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7089600000000 7089600000000 q328)))
       have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q693
       have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 708960000035448 q15
       have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q634 _ q697
       have q699 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q698
       have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q690 _ q699
       let q701 := OAI.NumberTheory.HeckeWeil.Money.scale 14179200000000 q328
       let q702 := q674 + (q686 + (q626 + q701))
       have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q702 _ q700
       have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q674 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960000035448 _ _ q686 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 708960000035448 q626 _ q701 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 708960000035448 708960000035448 q32)))
       let q705 := q147 + q634
       let q706 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q705
       let q707 := q690 + q706
       have q708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q707 _ q704
       let q710 := q674 + (q686 + (OAI.NumberTheory.HeckeWeil.Money.scale 1417920000070896 q32 + q701))
       have q711 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q710 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q690 q706 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q689 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       let q712 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q689
       let q713 := q712 + q706 + q710
       have q714 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q713 (q707 + q710) 1 q711
       have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q710 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q706 _ q712 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q705 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 _)))
       let q716 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q705
       have q717 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q713 (q712 + q716 + q710) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q715
       have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960000035448 q45 _ q408 q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 708960000035448 q10))
       have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q722
       have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q702 _ q723
       have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 708960000035448 q10) _ q668
       have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q726
       have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q727
       have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q687 _ q728
       let q731 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q631
       let q732 := q731 + q716
       have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q732 _ q679
       have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q732 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35448 q674 _ q628 q324 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35448 q374 q640 q673 q324 q620))
       let q738 := q640 + q673
       let q739 := q738 + q628
       have q740 := OAI.NumberTheory.HeckeWeil.Money.payZero 708960000035448 (q732 + q739)
       have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q739 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960000035448 q716 _ q731 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960000035448 q705 q635 _ q15 q698))
       have q743 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q31
       have q744 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q625 _ q743
       have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q627 _ q744
       have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q738 _ q745
       let q747 := q731 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635)
       have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q747 _ q746
       have q749 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q635 _ q749
       have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q731 _ q750
       let q752 := q533 + q625 + q627
       let q753 := q738 + q752
       have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q753 _ q751
       let q755 := q731 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q635)
       have q756 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q747 + q753) (q755 + q753) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q754
       have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q314
       have q758 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q757
       have q759 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q758
       have q760 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q759
       have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q760
       have q762 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q756 q761
       have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q24
       have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q314) _ q765
       have q767 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q766
       have q768 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q767
       have q769 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q755 _ q768
       have q771 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q642 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q636 _ q731 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q635 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
       have q772 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q731 + q636 + q642) (q755 + q642) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q771
       have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
       have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q773
       have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q636 _ q774
       have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q642 _ q775
       have q784 := fun (q606 : q323 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q324) (q607 : q314 = -q323) (q608 : q24 = q325) (q609 : q326 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q327)
         (q610 : q328 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q10) (q611 : q32 = q15) (q612 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q613 : q32 ≤ q10) (q614 : q328 ≤ q327) (q615 : q326 ≤ q324) (q616 : 0 < q15) (q617 : q31 ≤ q315) (q618 : q24 < q31) =>
         have q649 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q643 q648 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q606) :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q607 :);
         have q653 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q651 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 17724 _ _ q323 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q637 _ _ q323 q647)) q652 :);
         have q665 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q662 q664 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q608) :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q653 q665 :);
         have q667 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q649 q666 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q678 q680 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q609) :);
         have q695 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q692 q694 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q610) :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q681 q695 :);
         have q709 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q703 q708 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q611) :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q714 q717 q612 :);
         have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q709 q718 :); have q720 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q696 q719 :); have q721 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q667 q720 :);
         have q725 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 708960000035448 q702 q710 _ q32 q704) q724 q613 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 7089600000000 q687 q702 _ q328 q693) q729 q614 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q733 q734 q615 :);
         have q736 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q730 q735 :); have q737 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q725 q736 :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q740 q741 q616 :);
         have q763 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q748 q762 q617 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q742 q763 :); have q770 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q769
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q642 q755 q31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q752 q628 q641 q31 q745)) q618 :); have q782 := (fun (q619 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q777 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q772 q776 q619 :); have q778 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q770 q777 :);
         have q779 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q764 q778 :); have q780 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q737 q779 :); have q781 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q721 q780 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q781 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q782 :)
       have q785 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q784
       have q786 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q23
       have q787 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q252
       let q791 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q27
       have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q23 + q791) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)
       have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q791 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q23)
       have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ q793
       have q795 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q792 q794
       have q802 := fun (q788 : q27 = q27) (q789 : 0 < q26) => have q796 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q795 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q27
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q791 _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q27))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q788) :); have q800 := (fun (q790 : q27 ≤ q23) =>
         have q797 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q791 _ _ q27
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q27))) q794 q790 :); have q798 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _)
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q26 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)) q789) q797 :); have q799 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q796 q798 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q799 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q800 :)
       have q803 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q252
       have q804 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
       have q805 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q804 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q9 99))
       have q806 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
       have q807 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q805 q806
       have q808 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q807 (@And.left _ _ (@ParamV.P_bounds u))
       have q809 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q803 q808
       have q810 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q809
       have q811 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
       have q812 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
       have q813 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q806 q812
       have q814 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
       have q815 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q813 q814
       have q816 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q811 q815
       have q817 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q816
       have q818 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q817 (ParamV.D_real u)
       have q819 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q810 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q818)
       have q820 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q819
       have q821 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q25) q820
       have q822 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q802 q312 q821
       have q823 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q786 _ _ _ q278 q787 q822
       have q824 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q810 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q818)
       have q825 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q803 q808
       have q826 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
       have q827 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 100
       have q828 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
       have q829 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q605 q785 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q15 q36 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q15) 128 q197) q823 q198 q197 q824 q825 q241 q152
         (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q14 (@exp_pos _) q195) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q826 q827 q828
         (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 2) (log_inv q25) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       let q835 := q35 + q227
       have q836 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q835 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q243 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q20 q250 q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q19 _ q96)))
       have q837 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 q272 _ q20 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q263 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496 _)))
       have q838 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q835 _ q837
       let q839 := q243 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q263 + q20)
       have q840 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q243 + (q272 + q20) + q835) (q839 + q835) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q838
       have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q839 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q227 _ q35 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q208 _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q207 _ q154)))
       have q842 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q840 q841
       have q853 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240 q10
       have q854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q853
       let q855 := OAI.NumberTheory.HeckeWeil.Money.scale 159516 q15
       let q856 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q855
       have q857 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q856 _ q854
       let q858 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q18
       let q859 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q24
       let q860 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q29
       let q861 := OAI.NumberTheory.HeckeWeil.Money.scale 159516 q32
       let q862 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q31 + q861
       let q863 := q860 + q862
       let q864 := q858 + q859 + q863
       have q865 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q864 _ q857
       let q866 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q45 + q856
       have q867 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 20 (q866 + q864) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 177240 q10 + q856 + q864) q10 q865
       have q868 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q18
       have q869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q859 _ q868
       have q870 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q863 _ q869
       have q871 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q866 _ q870
       have q873 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q24
       let q874 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q18
       have q875 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q874 _ q873
       have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q863 _ q875
       have q877 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q866 _ q876
       have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q10
       have q879 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q878
       have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q856 _ q879
       let q881 := q874 + q64
       let q882 := q881 + q863
       have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q882 _ q880
       let q884 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q10
       let q885 := q884 + q856
       have q886 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 2 (q866 + q882) (q885 + q882) q10 q883
       have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q885 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q863 q881 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q108 q860 q862 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q29)))
       have q891 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q881 + (q108 + q862)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q856 _ q884 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q855 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 8862 _)))
       have q892 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q881 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q862 _ q108 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q624 q861 q31
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q31)))
       have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q884 + (OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q855)) _ q892
       have q894 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q891 q893
       have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 159516 q15
       have q897 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q896
       have q898 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q884 _ q897
       let q899 := q624 + q861
       let q900 := q881 + (q108 + q899)
       have q901 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ q898
       have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q881 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 q899 _ q108 q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 q861 _ q624 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 159516 159516 q32)))
       let q903 := OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147
       let q904 := q884 + q903
       have q905 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q904 _ q902
       let q907 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q10
       let q908 := q881 + (q108 + (q624 + OAI.NumberTheory.HeckeWeil.Money.scale 319032 q32))
       let q909 := q907 + q903 + q908
       have q910 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q909 (q904 + q908) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q904 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q884 q903 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q773)))
       have q911 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q903 _ q907 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q147 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 36586 10000 _)))
       let q912 := OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147
       have q913 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q909 (q907 + q912 + q908) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q911
       have q918 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q900 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 159516 q907 _ q912 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 _ _ _ q10
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 159516 q10)))
       have q920 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q29
       have q921 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q899 _ q920
       let q922 := q858 + q64
       have q923 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q922 _ q921
       let q924 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 177240 q10
       let q925 := q924 + q912
       have q926 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q925 _ q923
       let q929 := q922 + (q860 + q899)
       have q930 := OAI.NumberTheory.HeckeWeil.Money.payZero 159516 (q925 + q929)
       have q931 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q929 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 q912 _ q924 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 q147 q855 _ q15 q896))
       have q933 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q860 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q624 q861 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q31))
       have q934 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q922 _ q933
       let q935 := q924 + (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q855)
       have q936 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q935 _ q934
       have q937 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46586 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q855 _ q937
       have q939 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q924 _ q938
       let q940 := q922 + q863
       have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q940 _ q939
       let q942 := q924 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q855)
       have q943 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 1 (q935 + q940) (q942 + q940) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q941
       have q944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q922 _ q863 q24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q64 q859 q858 q24 q873))
       have q945 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q943 q944
       have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q864 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q856 _ q924 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q855 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
       have q948 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q924 + q856 + q864) (q942 + q864) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q947
       have q956 := fun (q843 : q18 = OAI.NumberTheory.HeckeWeil.Money.scale 20 q10) (q844 : q24 = q325) (q845 : q29 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q31) (q846 : q32 = q15)
         (q847 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q848 : q32 ≤ q10) (q849 : q18 < q29) (q850 : 0 < q15)
         (q851 : q31 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q24) => have q872 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q871
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q843) :); have q887 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q844 :); have q888 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q877 q886 q887 :);
         have q889 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q872 q888 :); have q895 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q890 q894 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q29 _ q845) :);
         have q906 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q901 q905 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q846) :); have q914 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q910 q913 q847 :);
         have q915 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q906 q914 :); have q916 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q895 q915 :); have q917 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q889 q916 :);
         have q919 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 159516 q900 q908 _ q32 q902) q918 q848 :); have q927 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q900 _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q881 _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q858 q874 q64 q18 q868))) q926 q849 :);
         have q928 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q919 q927 :); have q932 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q930 q931 q850 :);
         have q946 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q936 q945 q851 :); have q954 := (fun (q852 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
         have q949 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q948 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q864 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q924 _ q856 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q773))) q852 :); have q950 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q946 q949 :); have q951 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q932 q950 :);
         have q952 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q928 q951 :); have q953 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q917 q952 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q953 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q954 :)
       let q960 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q263 + q20
       let q961 := q49 + q960
       have q962 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q961 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q42 _ q35 q36
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q38 _ q41 q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q37 q207 _ q36 q168)))
       have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
       have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q48 _ q963
       have q965 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q960 _ q964
       let q966 := q35 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q207 + q41)
       have q967 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q966 _ q965
       have q968 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q962 q967
       have q969 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 75482795759870253719299608918944551738015744
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q970 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q969
       have q971 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q970
       have q972 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q971
       have q973 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q966 _ q972
       let q974 := q839 + q966
       have q975 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q974 (q243 + q960 + q966) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q973
       have q976 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q975
       have q977 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q968 q976
       have q978 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q961 + q43) q974 q330 q977
       have q979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q17 q20 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q263 q16 _ q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999317696423263157077524952940892487241527458107 1733 q15)))
       have q980 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q979
       have q981 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q978 q980 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q15 q36 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q15) 128 q197)
       have q986 := fun (q7 : ¬2 * ((q8 ^ 2)⁻¹ + ParamV.X u ^ 2 * 1) ≤ ParamV.X u ^ 20) => have q131 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q130 q7 :); have q132 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q131 :);
         have q133 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q9 10) q132 :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q133 :);
         have q135 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q134 :); have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q106 q113 q135 :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q103 q136 :);
         have q201 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q137 q200 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q201 :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q253 q132 :);
         have q255 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q245 q251 q254 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q242 q255 :); have q257 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q226 q256 :);
         have q287 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q286 q133 :); have q830 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q321 q829 q287 :); have q831 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q311 q312 q830 :);
         have q832 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q278 _ q292 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q23 q24 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q23) 1) q287 q831 :);
         have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q265 q277 q832 :); have q834 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q260 q833 :); have q957 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q956
         (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 20) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q9 2) q134 q152 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q241 q254 q197 q832 :);
         have q958 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q594 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q957 :); have q959 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q836 q842 q958 :);
         have q982 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q959 q981 :); have q983 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q834 q982 :); have q984 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q257 q983 :);
         have q985 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q202 q984 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q985 :)
       have q987 := le_imp_le_of_le_of_le (@mul_le_mul_of_nonneg_left ℝ _ _ _ _ _ _ q2 (@add_le_add ℝ _ _ q3 (@covariant_swap_add_of_covariant_add _ _ _ q3) _ _ _ _ (@le_refl ℝ _ _) htb) (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2))))
         (@le_refl ℝ instPreorder (ParamV.X u ^ 20)) (Classical.byContradiction q986)
       have q988 := le_imp_le_of_le_of_le q6 (@le_refl ℝ instPreorder (ParamV.X u ^ 20)) q987
       exact le_imp_le_of_le_of_le q1 (@le_refl ℝ instPreorder (ParamV.X u ^ 20)) q988)
    · simpa using freq 0 (by simp)

end SAV.Approx
