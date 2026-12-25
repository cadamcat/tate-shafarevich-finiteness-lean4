-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Foil

/- Modified from ShaFiniteness.Arch.FoilMove; see also credits in ShaFiniteness. -/

/-!
# Comparator leakage under ordinary formal motion

Work probe-block by probe-block with slightly different cuts at
input and output: their score difference pays for the cost of
moving that far on the probe.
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

omit [t.Valid] [FlagTheory] in
set_option maxHeartbeats 4000000 in
lemma taper_paymentV (hs : 0 < s) {a b x y : ℝ} {p q : ℕ}
    (ha : a = C0 - p * bevelV u) (hb : b = C0 - q * bevelV u)
    (hx : x ≤ a) (hy : b ≤ y + bevelV u) (h : blurV u ≤ x-y) :
    b ≤ a ∧ p ≤ q ∧ fundV u s * (2*(x-y)) ≤ c.span (q-p) := by
  (suffices qqq0 : 2 * bevelV u ≤ blurV u → b ≤ a ∧ p ≤ q ∧ fundV u s * (2 * (x - y)) ≤ span c (q - p) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let qq3 : ℝ := Nat.cast (Param.r u.base)
      let qq4 := Real.log qq3
      have qq13 := fun (qq5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq6 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq5 :);
        have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq6 :); have qq12 := (fun (qq7 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq10 := (HeckeWeil.Money.stepTL _ _ _ qq9
        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq7) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepTT _ _ _ qq8 qq10) :) :); (HeckeWeil.Money.refuteLe _ _ qq12 :)
      have qq14 := HeckeWeil.Money.protectCut _ qq13 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have qq15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have qq17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq16
      have qq18 := HeckeWeil.Money.NormLemma.tr _ _ _ qq17 (@HeckeWeil.Money.NormLemma.ti1' _)
      have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq18
      let qq20 : ℝ := Nat.cast u.base.t
      have qq21 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq19) (HeckeWeil.Money.NormLemma.rr qq20)
      have qq22 := HeckeWeil.Money.Translate.yes _ _ qq21 (Param.t_big u.base)
      have qq23 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq22
      let qq25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq20)
      let qq26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq20
      have qq29 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq25) _ (HeckeWeil.Money.payLeaf 0 1 qq26)
      have qq30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq29
      have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq26) _ (HeckeWeil.Money.payLeaf 1 1 qq25)
      have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq31
      have qq37 := fun (qq24 : qq25 = qq26) (qq27 : qq25 ≤ qq4) => have qq33 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq30 qq32 (HeckeWeil.Money.flipEq _ _ qq24) :); have qq36 := (fun (qq28 : qq4 < qq26) =>
        have qq34 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq25 qq4 qq32 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq27) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq26
        (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq30 qq28) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq33 qq34) :) :); (HeckeWeil.Money.refuteLt _ _ qq36 :)
      have qq38 := HeckeWeil.Money.NormLemma.ticomm qq20 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq39 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have qq40 := HeckeWeil.Money.DB.rpPos _ qq20 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have qq41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq20 qq20
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq20)))
      have qq42 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq41
      have qq43 := HeckeWeil.Money.Translate.yes _ _ qq42 (Param.r_eq u.base)
      have qq44 := HeckeWeil.Money.DB.logPosLe _ _ qq40 (HeckeWeil.Money.flipEq _ _ qq43)
      have qq45 := HeckeWeil.Money.protectCut _ qq37 (HeckeWeil.Money.DB.rpLog _ _ _ qq38 qq39) qq44
      have qq46 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq4) (HeckeWeil.Money.DB.mulPP _ _ qq14 qq23) qq45
      let qq48 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
      have qq52 := fun (qq47 : qq48 ≤ 0) => have qq51 := (fun (qq49 : 0 < qq4) => have qq50 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq49 :); (HeckeWeil.Money.absurdLt _ _ qq50 qq47 :) :);
        (HeckeWeil.Money.refuteLt _ _ qq51 :)
      let qq54 := HeckeWeil.Money.scale 1 qq48
      let qq55 := HeckeWeil.Money.scale 100 qq4
      let qq57 := Real.log (qq3 ^ 100)
      let qq58 := Real.log (P u)
      let qq61 := Real.log qq4
      let qq62 := Real.log qq58
      let qq63 := Real.log qq26
      let qq64 := Real.log qq20
      let qq65 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq62
      let qq68 := P u ^ 88000
      let qq69 := Real.log qq68⁻¹
      let qq70 : ℝ := Nat.cast (rowsV u)
      let qq71 := qq70⁻¹
      let qq72 := Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0 * qq71)
      let qq74 := Real.log (P u ^ 90000)
      let qq75 := Real.log qq70
      let qq79 := Real.log qq71
      let qq96 := Real.log qq68
      let qq99 := HeckeWeil.Money.scale 2048 qq79
      let qq100 := HeckeWeil.Money.scale 2048 qq69 + qq99
      have qq101 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeaf 0 2048 qq96)
      let qq102 := HeckeWeil.Money.scale 184320000 qq58
      let qq103 := qq102 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      let qq104 := HeckeWeil.Money.scale 2048 qq72
      let qq105 := qq104 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
      let qq106 := HeckeWeil.Money.scale 2048 qq74 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))
      let qq107 := HeckeWeil.Money.scale 2048 qq75 + qq105 + qq106
      have qq108 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payRight _ _ _ qq103 _ qq101)
      have qq109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 184320000 180224000 qq58)
      let qq110 := HeckeWeil.Money.scale 0 qq96 + qq100
      have qq111 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq109)
      let qq112 := HeckeWeil.Money.scale 364544000 qq58 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      have qq113 := HeckeWeil.Money.payScale 2048 88000 (qq103 + qq110 + qq107) (qq112 + qq110 + qq107) qq58 qq111
      have qq115 := HeckeWeil.Money.payLeft _ _ _ qq99 _ (HeckeWeil.Money.payLeaf 2048 2048 qq69)
      let qq116 := HeckeWeil.Money.scale 2048 qq96
      have qq117 := HeckeWeil.Money.payRight _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq115)
      let qq119 := HeckeWeil.Money.scale 4096 qq69
      have qq120 := HeckeWeil.Money.payRight _ _ _ qq119 _ (HeckeWeil.Money.payLeaf 0 2048 qq79)
      have qq121 := HeckeWeil.Money.payRight _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq120)
      let qq122 := qq116 + (qq119 + HeckeWeil.Money.scale 0 qq79)
      let qq123 := qq112 + qq122
      have qq124 := HeckeWeil.Money.payRight _ _ _ qq123 _ (@HeckeWeil.Money.payLeft 2048 _ _ qq106 qq75 (@HeckeWeil.Money.payLeft 2048 _ _ qq105 qq75 (@HeckeWeil.Money.payLeaf 0 2048 qq75)))
      let qq127 := HeckeWeil.Money.scale 0 qq75
      let qq128 := qq127 + qq105
      let qq129 := qq128 + qq106
      have qq130 := HeckeWeil.Money.payLeft _ _ _ qq129 _ (@HeckeWeil.Money.payLeft 184320000 _ qq112 qq122 qq58 (@HeckeWeil.Money.payLeft 184320000 _ _ _ qq58 (@HeckeWeil.Money.payLeaf 180224000 184320000 qq58)))
      let qq131 := HeckeWeil.Money.scale 180224000 qq58
      let qq132 := qq131 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + qq122
      have qq133 := HeckeWeil.Money.payScale 2048 90000 (qq132 + qq129) (qq123 + qq129) qq58 qq130
      have qq134 := HeckeWeil.Money.payRight _ _ _ qq132 _ (@HeckeWeil.Money.payRight 2048 qq106 _ qq128 qq74 (@HeckeWeil.Money.payLeft 2048 _ _ _ qq74 (@HeckeWeil.Money.payLeaf 2048 2048 qq74)))
      have qq136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
      have qq137 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq136)
      let qq138 := HeckeWeil.Money.scale 4096 qq74
      let qq139 := qq138 + (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))
      have qq140 := HeckeWeil.Money.payLeft _ _ _ (qq128 + qq139) _ qq137
      have qq142 := HeckeWeil.Money.payLeft _ _ _ qq139 _ (@HeckeWeil.Money.payRight 2048 _ qq105 qq127 _ (@HeckeWeil.Money.payRight 2048 _ _ qq104 _ (@HeckeWeil.Money.payLeaf 0 2048 _)))
      let qq143 := qq131 + (HeckeWeil.Money.scale 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + qq122
      have qq144 := HeckeWeil.Money.payLeaf 20480 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have qq145 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ qq144
      let qq146 := qq127 + (qq104 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)))
      have qq147 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq138 _ qq145)
      let qq148 := qq138 + (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))
      let qq149 := qq146 + qq148
      let qq150 := qq143 + qq149
      have qq151 := HeckeWeil.Money.payScale 2048 10 (qq143 + (qq146 + qq139)) qq150 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq143 _ qq147)
      have qq152 := HeckeWeil.Money.payLeaf 2048 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))
      have qq153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq152
      have qq154 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq138 _ qq153)
      have qq155 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq151 (HeckeWeil.Money.payRight _ _ _ qq143 _ qq154)
      have qq158 := HeckeWeil.Money.payLeaf 512000 45056 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ qq158
      have qq160 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq159)
      have qq161 := HeckeWeil.Money.payScale 2048 22 qq150 (qq131 + (HeckeWeil.Money.scale 557056 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + qq122 + qq149) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq149 _ qq160)
      have qq162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 557056 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log 1))
      have qq163 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq162)
      have qq164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq161 (HeckeWeil.Money.payLeft _ _ _ qq149 _ qq163)
      have qq166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2048 qq72)
      have qq167 := HeckeWeil.Money.payLeft _ _ _ qq148 _ (HeckeWeil.Money.payRight _ _ _ qq127 _ qq166)
      let qq168 := qq131 + (HeckeWeil.Money.scale 557056 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      let qq169 := qq168 + qq122
      have qq170 := HeckeWeil.Money.payLeaf 0 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
      let qq171 := HeckeWeil.Money.scale 0 qq72
      have qq172 := HeckeWeil.Money.payRight _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq171 _ qq170)
      have qq173 := HeckeWeil.Money.payRight _ _ _ qq169 _ (HeckeWeil.Money.payLeft _ _ _ qq148 _ qq172)
      have qq174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq173 (@HeckeWeil.Money.payLeft 2048 qq169 _ _ qq79 (@HeckeWeil.Money.payRight 2048 qq122 _ qq168 qq79 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq120)))
      have qq176 := HeckeWeil.Money.payLeaf 557056 95110 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq177 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ qq176
      let qq178 := qq116 + (qq119 + qq99)
      have qq179 := HeckeWeil.Money.payLeft _ _ _ qq178 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq177)
      let qq180 := qq171 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
      let qq181 := qq127 + qq180
      let qq182 := qq181 + qq139
      let qq183 := qq168 + qq178
      let qq184 := qq183 + qq182
      let qq185 := qq131 + (HeckeWeil.Money.scale 652166 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1))
      let qq186 := qq185 + qq178
      have qq187 := HeckeWeil.Money.payScale 5 19022 qq184 (qq186 + qq182) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq179)
      have qq190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _
        (HeckeWeil.Money.payLeaf 2048 2048 qq74)
      have qq191 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payRight _ _ _ qq181 _ qq190)
      have qq192 := HeckeWeil.Money.payRight _ _ _ qq186 _ (@HeckeWeil.Money.payLeft 2048 qq181 _ qq106 qq75 (@HeckeWeil.Money.payLeft 2048 qq127 _ qq180 qq75 (@HeckeWeil.Money.payLeaf 0 2048 qq75)))
      have qq194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2048 qq72)
      have qq195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 qq75) _ qq194
      let qq196 := qq116 + qq100
      have qq197 := HeckeWeil.Money.payRight _ _ _ (qq185 + qq196) _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq195)
      have qq199 := HeckeWeil.Money.payLeaf 140166 512000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ qq199
      have qq201 := HeckeWeil.Money.payLeft _ _ _ qq196 _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq200)
      have qq202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 140166 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 180224000 4096000 qq58)
      have qq203 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq196 _ qq202)
      have qq204 := HeckeWeil.Money.payScale 512000 8 (qq131 + (HeckeWeil.Money.scale 140166 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + qq196 + qq107) (qq102 + (HeckeWeil.Money.scale 140166
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2048 (Real.log 1)) + qq196 + qq107) qq58 qq203
      have qq208 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq58) 3
      have qq209 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq212 := fun (qq205 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < qq65) (qq206 : 0 < qq58) => have qq211 := (fun (qq207 : HeckeWeil.Money.scale 8 qq58 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
        have qq210 := (HeckeWeil.Money.Bridge.cmpLe _ (HeckeWeil.Money.scale 8 qq58) _ qq208 _ _ _ qq209 qq206 qq207 :); (HeckeWeil.Money.absurdLe _ _ qq210 qq205 :) :); (HeckeWeil.Money.refuteLe _ _ qq211 :)
      have qq217 := fun (qq213 : 0 < qq48) => have qq216 := (fun (qq214 : qq4 ≤ 0) => have qq215 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq214 :); (HeckeWeil.Money.absurdLe _ _ qq215 qq213 :) :);
        (HeckeWeil.Money.refuteLe _ _ qq216 :)
      have qq224 := HeckeWeil.Money.payLeaf 140166 371834 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log 1)) _ qq224
      have qq226 := HeckeWeil.Money.payLeft _ _ _ qq196 _ (HeckeWeil.Money.payRight _ _ _ qq102 _ qq225)
      have qq232 := fun (qq227 : 0 ≤ qq26) (qq228 : 0 < qq20) => have qq231 := (fun (qq229 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq229 qq228) qq227 :);
        (HeckeWeil.Money.refuteLt _ _ qq231 :)
      have qq238 := fun (qq53 : qq54 = qq55 → qq25 = qq26 → 0 < qq48 → qq4 ≤ qq25 → 0 < qq26) (qq56 : qq57 = qq55 → qq54 = qq55 → qq57 ≤ qq58 → 0 < qq48 → HeckeWeil.Money.scale 32 qq4 ≤ qq58)
        (qq59 : qq57 = qq55 → qq54 = qq55 → qq57 ≤ qq58 → 0 < qq48 → HeckeWeil.Money.scale 64 qq4 < qq58) (qq60 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq61 < qq62 → qq63 ≤ qq61 → qq63 = Real.log (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + qq64 → Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq64 → HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → Real.log
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < qq65) (qq66 : qq26 ≤ qq4) (qq67 : qq69 < qq72) (qq73 : qq74 ≤ qq75) (qq76 : qq57 ≤ qq58) (qq77 : qq4 ≤ qq25) (qq78 : qq72 = Real.log
        (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) + qq79) (qq80 : qq25 = qq26) (qq81 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq64) (qq82 : 0 < qq20) (qq83 : HeckeWeil.Money.scale 4096 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq84 : Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0) = HeckeWeil.Money.scale 22 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq85 : Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
        (HeckeWeil.Money.NormLemma.qp 4194303 0)) (qq86 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq87 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) (qq88 : Real.log 1 = 0) (qq89 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (qq90 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (qq91 : qq54 = qq55) (qq92 : qq57 = qq55) (qq93 : qq74 = HeckeWeil.Money.scale 90000 qq58) (qq94 : qq79 = -qq75) (qq95 : qq69 = -qq96) (qq97 : qq96 = HeckeWeil.Money.scale 88000 qq58) =>
        have qq114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq108 qq113 (HeckeWeil.Money.weakenEq _ _ qq97) :); have qq118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2048 _ _ qq96
        (@HeckeWeil.Money.payLeft 2048 _ _ qq107 qq96 (@HeckeWeil.Money.payRight 2048 qq110 _ qq112 qq96 qq101))) (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq117) (HeckeWeil.Money.flipEq _ _ qq95) :);
        have qq125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq121) (HeckeWeil.Money.payNeg _ _ _ _ qq124) (HeckeWeil.Money.weakenEq _ _ qq94) :); have qq126 := (HeckeWeil.Money.stepLL _ _ _ qq114
        (HeckeWeil.Money.stepLL _ _ _ qq118 qq125) :); have qq135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq133 qq134 (HeckeWeil.Money.flipEq _ _ qq93) :); have qq141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq140
        (@HeckeWeil.Money.payZero 2048 _) (HeckeWeil.Money.weakenEq _ _ qq88) :); have qq156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq143 _ qq142) qq155 (@HeckeWeil.Money.weakenEq _ _ qq85) :);
        have qq157 := (HeckeWeil.Money.stepLL _ _ _ qq135 (HeckeWeil.Money.stepLL _ _ _ qq141 qq156) :); have qq165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq143 _ qq154) qq164
        (@HeckeWeil.Money.weakenEq _ _ qq84) :); have qq175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq169 _ qq167) qq174 (@HeckeWeil.Money.weakenEq qq72 _ qq78) :);
        have qq188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5 4096 _ _ _ (@HeckeWeil.Money.payRight 20480 _ _ _ _ (@HeckeWeil.Money.payRight 20480 qq139 qq148 _ _
        (HeckeWeil.Money.payRight _ _ _ qq138 _ qq145)))) qq187 qq83 :); have qq189 := (HeckeWeil.Money.stepLL _ _ _ qq165 (HeckeWeil.Money.stepLL _ _ _ qq175 qq188) :); have qq193 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq191 qq192 qq73 :);
        have qq198 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2048 _ qq186 _ qq69 (@HeckeWeil.Money.payRight 2048 _ qq178 qq185 qq69 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq115))) qq197 qq67 :); have qq237 := (fun
        (qq98 : 0 < qq48) => have qq218 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq4) _ (@HeckeWeil.Money.Bridge.dyadic _ qq4 qq61 (HeckeWeil.Money.Bridge.right qq4) 6) _ _ _ (HeckeWeil.Money.Bridge.right qq58)
        (HeckeWeil.Money.protectCut _ qq217 qq98) (qq59 qq92 qq91 qq76 qq98) :); have qq219 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq26) _ _ _ (HeckeWeil.Money.Bridge.right qq4)
        (qq53 qq91 qq80 qq98 qq77) qq66 :); have qq220 := (HeckeWeil.Money.DB.mulLogP _ _ (qq53 qq91 qq80 qq98 qq77) :); have qq221 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 qq4) _ (@HeckeWeil.Money.Bridge.dyadic _ qq4 qq61
        (HeckeWeil.Money.Bridge.right qq4) 5) _ _ _ (HeckeWeil.Money.Bridge.right qq58) (HeckeWeil.Money.protectCut _ qq217 qq98) (qq56 qq92 qq91 qq76 qq98) :); have qq222 := (HeckeWeil.Money.protectCut _ qq212
        (qq60 qq218 qq219 qq220 qq81 qq86 qq87 qq89 qq90) qq221 :); have qq223 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq201) qq204 qq222 :); have qq233 := (HeckeWeil.Money.relax _ _
        (qq53 qq91 qq80 qq98 qq77) :); have qq234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 371834 _) (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq226) (HeckeWeil.Money.protectCut _ qq232 qq233 qq82) :);
        have qq235 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq193 qq198) (HeckeWeil.Money.stepTL _ _ _ qq223 qq234) :); have qq236 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq126 qq157)
        (HeckeWeil.Money.stepLT _ _ _ qq189 qq235) :); (HeckeWeil.Money.crash _ qq236 :) :); (HeckeWeil.Money.refuteLt _ _ qq237 :)
      let qq244 := HeckeWeil.Money.scale 0 qq48
      let qq245 := HeckeWeil.Money.scale 100 qq26
      let qq246 := qq245 + HeckeWeil.Money.scale 100 qq25
      let qq247 := qq55 + qq244 + qq246
      have qq248 := HeckeWeil.Money.payScale 1 1 qq247 (qq55 + qq54 + qq246) qq48 (@HeckeWeil.Money.payLeft 1 _ _ _ qq48 (@HeckeWeil.Money.payRight 1 _ qq54 qq55 qq48 (@HeckeWeil.Money.payLeaf 0 1 qq48)))
      let qq249 := HeckeWeil.Money.scale 200 qq4 + qq244
      have qq250 := HeckeWeil.Money.payScale 1 100 qq247 (qq249 + qq246) qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq246 qq4 (@HeckeWeil.Money.payLeft 100 qq55 _ qq244 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
      have qq252 := HeckeWeil.Money.payRight _ _ _ qq245 _ (HeckeWeil.Money.payLeaf 0 100 qq25)
      let qq253 := HeckeWeil.Money.scale 0 qq25
      have qq254 := HeckeWeil.Money.payLeft _ _ _ qq253 _ (HeckeWeil.Money.payLeaf 100 100 qq26)
      let qq256 := HeckeWeil.Money.scale 200 qq26 + qq253
      have qq257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq4) _ (HeckeWeil.Money.payLeaf 0 1 qq48)
      have qq263 := fun (qq239 : qq54 = qq55) (qq240 : qq25 = qq26) (qq241 : 0 < qq48) (qq242 : qq4 ≤ qq25) => have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq248 qq250 (HeckeWeil.Money.weakenEq _ _ qq239) :);
        have qq255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq249 _ qq252) (HeckeWeil.Money.payRight _ _ _ qq249 _ qq254) (HeckeWeil.Money.weakenEq _ _ qq240) :); have qq258 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payZero 1 (qq249 + qq256)) (HeckeWeil.Money.payLeft _ _ _ qq256 _ qq257) qq241 :); have qq259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq4
        (@HeckeWeil.Money.payLeft 100 qq55 _ qq54 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4))) (@HeckeWeil.Money.payRight 100 _ qq246 _ qq25 qq252) qq242 :); have qq262 := (fun (qq243 : qq26 ≤ 0) =>
        have qq260 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq26 _ (@HeckeWeil.Money.payRight 100 _ qq256 _ qq26 qq254) (@HeckeWeil.Money.payZero 100 _) qq243) qq259 :); have qq261 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ qq251 qq255) (HeckeWeil.Money.stepTL _ _ _ qq258 qq260) :); (HeckeWeil.Money.crash _ qq261 :) :); (HeckeWeil.Money.refuteLe _ _ qq262 :)
      let qq269 := HeckeWeil.Money.scale 25 qq58
      let qq270 := qq269 + HeckeWeil.Money.scale 0 qq4
      let qq271 := HeckeWeil.Money.scale 17 qq48
      let qq272 := HeckeWeil.Money.scale 25 qq57
      let qq273 := qq271 + qq272
      let qq274 := qq269 + HeckeWeil.Money.scale 2500 qq4
      have qq275 := HeckeWeil.Money.payScale 25 100 (qq270 + qq273) (qq274 + qq273) qq4 (@HeckeWeil.Money.payLeft 2500 _ _ _ qq4 (@HeckeWeil.Money.payRight 2500 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 0 2500 qq4)))
      let qq277 := HeckeWeil.Money.scale 50 qq57
      let qq278 := qq244 + qq277
      let qq279 := qq270 + qq278
      have qq280 := HeckeWeil.Money.payScale 17 1 qq279 (qq270 + (qq271 + qq277)) qq48 (@HeckeWeil.Money.payRight 17 _ _ qq270 qq48 (@HeckeWeil.Money.payLeft 17 qq244 qq271 _ qq48 (@HeckeWeil.Money.payLeaf 0 17 qq48)))
      let qq281 := qq269 + HeckeWeil.Money.scale 1700 qq4
      have qq282 := HeckeWeil.Money.payScale 17 100 qq279 (qq281 + qq278) qq4 (@HeckeWeil.Money.payLeft 1700 qq270 _ qq278 qq4 (@HeckeWeil.Money.payRight 1700 _ _ qq269 qq4 (@HeckeWeil.Money.payLeaf 0 1700 qq4)))
      let qq285 := qq244 + qq272
      let qq286 := qq274 + qq285
      have qq287 := HeckeWeil.Money.payScale 25 32 (qq281 + qq285) qq286 qq4 (@HeckeWeil.Money.payLeft 800 qq281 qq274 _ qq4 (@HeckeWeil.Money.payRight 800 _ _ qq269 qq4 (@HeckeWeil.Money.payLeaf 1700 800 qq4)))
      have qq289 := HeckeWeil.Money.payLeft _ _ _ qq272 _ (HeckeWeil.Money.payLeaf 0 17 qq48)
      have qq294 := fun (qq264 : qq57 = qq55) (qq265 : qq54 = qq55) (qq266 : qq57 ≤ qq58) (qq267 : 0 < qq48) => have qq276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq275 (@HeckeWeil.Money.payRight 25 qq273 _ qq270 qq57
        (@HeckeWeil.Money.payRight 25 qq272 _ qq271 qq57 (@HeckeWeil.Money.payLeaf 25 25 qq57))) (HeckeWeil.Money.flipEq _ _ qq264) :); have qq283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq280 qq282 (HeckeWeil.Money.weakenEq _ _ qq265) :);
        have qq284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 _ qq278 qq281 qq57 (@HeckeWeil.Money.payRight 25 qq272 qq277 qq244 qq57 (@HeckeWeil.Money.payLeaf 25 25 qq57)))
        (@HeckeWeil.Money.payLeft 25 qq281 _ _ qq58 (@HeckeWeil.Money.payLeft 25 qq269 _ _ qq58 (@HeckeWeil.Money.payLeaf 25 25 qq58))) qq266 :); have qq290 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 qq286)
        (HeckeWeil.Money.payRight _ _ _ qq274 _ qq289) qq267 :); have qq293 := (fun (qq268 : qq58 < HeckeWeil.Money.scale 32 qq4) => have qq288 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 qq281 _ _ qq58
        (@HeckeWeil.Money.payLeft 25 qq269 _ _ qq58 (@HeckeWeil.Money.payLeaf 25 25 qq58))) qq287 qq268 :); have qq291 := (HeckeWeil.Money.stepLT _ _ _ qq284 (HeckeWeil.Money.stepTT _ _ _ qq288 qq290) :);
        have qq292 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq276 qq283) qq291 :); (HeckeWeil.Money.crash _ qq292 :) :); (HeckeWeil.Money.refuteLt _ _ qq293 :)
      let qq300 := HeckeWeil.Money.scale 9 qq48
      let qq301 := qq300 + qq272
      have qq302 := HeckeWeil.Money.payScale 25 100 (qq270 + qq301) (qq274 + qq301) qq4 (@HeckeWeil.Money.payLeft 2500 qq270 qq274 _ qq4 (@HeckeWeil.Money.payRight 2500 _ _ qq269 qq4 (@HeckeWeil.Money.payLeaf 0 2500 qq4)))
      have qq304 := HeckeWeil.Money.payScale 9 1 qq279 (qq270 + (qq300 + qq277)) qq48 (@HeckeWeil.Money.payRight 9 qq278 _ qq270 qq48 (@HeckeWeil.Money.payLeft 9 qq244 qq300 qq277 qq48 (@HeckeWeil.Money.payLeaf 0 9 qq48)))
      let qq305 := qq269 + HeckeWeil.Money.scale 900 qq4
      have qq306 := HeckeWeil.Money.payScale 9 100 qq279 (qq305 + qq278) qq4 (@HeckeWeil.Money.payLeft 900 qq270 _ qq278 qq4 (@HeckeWeil.Money.payRight 900 _ _ qq269 qq4 (@HeckeWeil.Money.payLeaf 0 900 qq4)))
      have qq308 := HeckeWeil.Money.payRight _ _ _ qq244 _ (HeckeWeil.Money.payLeaf 25 25 qq57)
      have qq310 := HeckeWeil.Money.payRight _ _ _ qq269 _ (HeckeWeil.Money.payLeaf 900 1600 qq4)
      have qq311 := HeckeWeil.Money.payScale 25 64 (qq305 + qq285) qq286 qq4 (HeckeWeil.Money.payLeft _ _ _ qq285 _ qq310)
      have qq313 := HeckeWeil.Money.payLeft _ _ _ qq272 _ (HeckeWeil.Money.payLeaf 0 9 qq48)
      have qq318 := fun (qq295 : qq57 = qq55) (qq296 : qq54 = qq55) (qq297 : qq57 ≤ qq58) (qq298 : 0 < qq48) => have qq303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq302 (@HeckeWeil.Money.payRight 25 qq301 _ qq270 qq57
        (@HeckeWeil.Money.payRight 25 qq272 qq277 qq300 qq57 (@HeckeWeil.Money.payLeaf 25 25 qq57))) (HeckeWeil.Money.flipEq _ _ qq295) :); have qq307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq304 qq306
        (HeckeWeil.Money.weakenEq _ _ qq296) :); have qq309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq305 _ qq308) (@HeckeWeil.Money.payLeft 25 qq305 _ qq285 qq58 (@HeckeWeil.Money.payLeft 25 qq269 _ _ qq58
        (@HeckeWeil.Money.payLeaf 25 25 qq58))) qq297 :); have qq314 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 qq286) (HeckeWeil.Money.payRight _ _ _ qq274 _ qq313) qq298 :); have qq317 := (fun
        (qq299 : qq58 ≤ HeckeWeil.Money.scale 64 qq4) => have qq312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 qq305 _ qq285 qq58 (@HeckeWeil.Money.payLeft 25 qq269 _ _ qq58
        (@HeckeWeil.Money.payLeaf 25 25 qq58))) qq311 qq299 :); have qq315 := (HeckeWeil.Money.stepLT _ _ _ qq309 (HeckeWeil.Money.stepLT _ _ _ qq312 qq314) :); have qq316 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ qq303 qq307) qq315 :); (HeckeWeil.Money.crash _ qq316 :) :); (HeckeWeil.Money.refuteLe _ _ qq317 :)
      have qq328 := HeckeWeil.Money.payLeaf 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have qq329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq328
      let qq330 := HeckeWeil.Money.scale 10000 qq62
      let qq331 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq330
      let qq332 := HeckeWeil.Money.scale 10000 qq61
      let qq333 := qq332 + HeckeWeil.Money.scale 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq334 := HeckeWeil.Money.scale 10000 qq63
      let qq335 := qq334 + (HeckeWeil.Money.scale 10000 qq64 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
      let qq336 := qq333 + qq335
      have qq337 := HeckeWeil.Money.payLeft _ _ _ qq336 _ (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq329)
      let qq338 := HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331
      let qq339 := qq338 + qq336
      let qq340 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331
      have qq341 := HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq339 (qq340 + qq336) 1 qq337
      have qq342 := HeckeWeil.Money.payLeaf 10000 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have qq343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1) _ qq342
      have qq344 := HeckeWeil.Money.payLeft _ _ _ qq336 _ (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq343)
      have qq345 := HeckeWeil.Money.payScale 10000 1 qq339 (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 20000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331 + qq336)
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq344
      have qq347 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have qq348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 qq64) _ qq347
      have qq349 := HeckeWeil.Money.payRight _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq334 _ qq348)
      have qq351 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq352 := qq332 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq353 := HeckeWeil.Money.scale 0 qq64 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have qq354 := HeckeWeil.Money.payLeft 10000 qq352 qq333 (qq334 + qq353) (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (HeckeWeil.Money.payRight _ _ _ qq332 _ qq351)
      have qq355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
        (HeckeWeil.Money.payLeaf 0 10000 qq64)
      have qq356 := HeckeWeil.Money.payRight _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq334 _ qq355)
      have qq357 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq338 _ qq354) (HeckeWeil.Money.payRight _ _ _ qq338 _ qq356)
      have qq358 := HeckeWeil.Money.payLeft _ _ _ qq353 _ (HeckeWeil.Money.payLeaf 10000 10000 qq63)
      have qq359 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payRight _ _ _ qq352 _ qq358)
      have qq361 := HeckeWeil.Money.payLeaf 0 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1
      have qq362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq361
      let qq363 := HeckeWeil.Money.scale 20000 qq63
      let qq364 := qq352 + (qq363 + qq353)
      have qq365 := HeckeWeil.Money.payLeft _ _ _ qq364 _ (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq362)
      let qq366 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331 + qq364
      have qq367 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062388 6931 qq366 (qq338 + qq364) 1 qq365
      have qq368 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq330 _ qq368)
      let qq370 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001247760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq330) + qq364
      have qq371 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062388 10000 qq366 qq370 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ qq364 _ qq369)
      have qq374 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623970000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623790000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq330 _ qq374)
      let qq376 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623970000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq330
      let qq377 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq376 + qq364
      have qq378 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062379 10000 qq377 qq370 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ qq364 _ qq375)
      have qq379 := HeckeWeil.Money.payLeaf 0 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1
      have qq380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq379
      have qq381 := HeckeWeil.Money.payLeft _ _ _ qq364 _ (HeckeWeil.Money.payLeft _ _ _ qq376 _ qq380)
      let qq382 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq376
      have qq383 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062379 6932 qq377 (qq382 + qq364) 1 qq381
      have qq385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq64) _ qq347
      have qq386 := HeckeWeil.Money.payRight _ _ _ qq352 _ (HeckeWeil.Money.payRight _ _ _ qq363 _ qq385)
      have qq387 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
        (HeckeWeil.Money.payLeaf 0 10000 qq64)
      have qq388 := HeckeWeil.Money.payRight _ _ _ qq352 _ (HeckeWeil.Money.payRight _ _ _ qq363 _ qq387)
      have qq390 := HeckeWeil.Money.payRight _ _ _ qq382 _ (@HeckeWeil.Money.payLeft 10000 qq352 _ qq335 qq61 (@HeckeWeil.Money.payLeft 10000 qq332 _ _ qq61 (@HeckeWeil.Money.payLeaf 10000 10000 qq61)))
      have qq392 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq330 _ qq392)
      let qq394 := qq352 + qq335
      let qq395 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq330) + qq394
      have qq396 := HeckeWeil.Money.payScale 10000 6 qq395 (qq382 + qq394) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq393)
      have qq397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
        (HeckeWeil.Money.payLeaf 10000 10000 qq62)
      have qq398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq397
      have qq400 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000623880000 30000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have qq401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000432411228 1 + HeckeWeil.Money.scale 10000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq330 _ qq400)
      have qq402 := HeckeWeil.Money.payScale 10000 3 (qq340 + qq394) qq395 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq401)
      have qq403 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq402 (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq398)
      have qq404 := HeckeWeil.Money.payLeft _ _ _ qq335 _ (HeckeWeil.Money.payRight _ _ _ qq332 _ qq351)
      have qq410 := fun (qq319 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq61 < qq62) (qq320 : qq63 ≤ qq61) (qq321 : qq63 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq64) (qq322 : Real.log
        (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq64) (qq323 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq324 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq325 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (qq326 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
        have qq346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq341 qq345 (@HeckeWeil.Money.flipEq _ _ qq326) :); have qq350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq344 (HeckeWeil.Money.payRight _ _ _ qq338 _ qq349)
        (@HeckeWeil.Money.flipEq _ _ qq325) :); have qq360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq357 qq359 (@HeckeWeil.Money.flipEq qq63 _ qq321) :); have qq372 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq367 qq371 qq324 :);
        have qq373 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq346 qq350) (HeckeWeil.Money.stepLT _ _ _ qq360 qq372) :); have qq384 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq378 qq383 qq323 :);
        have qq389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq382 _ qq386) (HeckeWeil.Money.payRight _ _ _ qq382 _ qq388) qq322 :); have qq391 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payRight 10000 _ _ qq382 qq63 (@HeckeWeil.Money.payRight 10000 qq335 _ qq352 qq63 (@HeckeWeil.Money.payLeft 10000 qq334 qq363 _ qq63 (HeckeWeil.Money.payLeaf 10000 10000 qq63)))) qq390 qq320 :);
        have qq399 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq396 qq390) (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq398) qq319 :); have qq409 := (fun (qq327 : qq65 ≤ Real.log (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) => have qq405 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq403 (HeckeWeil.Money.payRight _ _ _ qq340 _ qq404) qq327 :); have qq406 := (HeckeWeil.Money.stepLT _ _ _ qq391
        (HeckeWeil.Money.stepTL _ _ _ qq399 qq405) :); have qq407 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq384 qq389) qq406 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq373 qq407) :) :);
        (HeckeWeil.Money.refuteLe _ _ qq409 :)
      have qq411 := HeckeWeil.Money.stepTL _ _ _ qq40 (HeckeWeil.Money.flipEq _ _ qq43)
      have qq412 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
        (@HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _ (HeckeWeil.Money.NormLemma.rr qq3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq3 99))
      have qq413 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq412 (HeckeWeil.Money.NormLemma.rr (P u))
      have qq414 := HeckeWeil.Money.Translate.yes _ _ qq413 (@And.left _ _ (@P_bounds u))
      have qq415 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq411) qq414
      have qq416 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq68) (HeckeWeil.Money.DB.evenPos _ 88000 qq415)
      have qq417 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
      have qq418 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
      have qq419 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
      have qq420 := HeckeWeil.Money.NormLemma.tr _ _ _ qq417 (HeckeWeil.Money.NormLemma.tr _ _ _ qq418 qq419)
      have qq421 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq420
      have qq422 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq421
      have qq423 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
      have qq424 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq422 qq423)
      have qq425 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq424
      have qq426 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
      have qq427 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq425 qq426) (HeckeWeil.Money.NormLemma.rr qq71)
      have qq428 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 * qq71) _ (HeckeWeil.Money.Translate.rdiv (2 * C0) qq70) qq427
      have qq429 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq428
      have qq430 := HeckeWeil.Money.NormLemma.tr _ _ _ qq429 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ qq71) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq71 qq71
        (@HeckeWeil.Money.NormLemma.qp_mul 1 0 199999999999999999999 0 399999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr qq71)))
      have qq431 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
      have qq432 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have qq433 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
      have qq434 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq432 qq433)
      have qq435 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq434
      have qq436 := HeckeWeil.Money.NormLemma.tr _ _ _ qq435 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
      have qq437 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) qq436
      have qq438 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq437)
      have qq439 := HeckeWeil.Money.NormLemma.tr _ _ _ qq438 (HeckeWeil.Money.NormLemma.ti1' (qq68⁻¹))
      have qq440 := HeckeWeil.Money.Translate.r_le (2 * bevelV u) (blurV u) _ _ qq430 (HeckeWeil.Money.NormLemma.tr _ _ _ qq431 qq439)
      have qq442 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have qq443 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
      have qq444 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq442 qq443)
      have qq445 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq444
      have qq446 := HeckeWeil.Money.NormLemma.tr _ _ _ qq445 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
      have qq447 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) qq446
      have qq448 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq447 (HeckeWeil.Money.NormLemma.rr qq70)
      have qq449 := HeckeWeil.Money.Translate.yes _ _ qq448 (@And.left _ _ (@rows_boundsV u))
      have qq450 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq415) qq449
      have qq451 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq411) qq414
      have qq452 := HeckeWeil.Money.DB.logPosLe _ _ qq411 (HeckeWeil.Money.weakenEq _ _ qq43)
      have qq454 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have qq455 := HeckeWeil.Money.LogConst.splitLog 4194303 1 22 0 rfl
      have qq456 := HeckeWeil.Money.LogConst.splitLog 399999999999999999999 24 10 4194303 rfl
      have qq457 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have qq460 := fun (qq1 : ¬2 * bevelV u ≤ blurV u) => have qq441 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq440 qq1) :); have qq453 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.stepLT _ _ _
        (@HeckeWeil.Money.DB.Same.nn qq68 _ (HeckeWeil.Money.DB.invSame qq68) (@HeckeWeil.Money.DB.evenNN _ 44000)) qq441) :); have qq458 := (HeckeWeil.Money.protectCut _ qq238 (HeckeWeil.Money.protectCut _ qq263)
        (HeckeWeil.Money.protectCut _ qq294) (HeckeWeil.Money.protectCut _ qq318) (HeckeWeil.Money.protectCut _ qq410) qq45 (HeckeWeil.Money.DB.logPosLt _ _ qq416 qq441) qq450 qq451 qq452 qq453 (HeckeWeil.Money.DB.rpLog _ _ _ qq38 qq39)
        (@HeckeWeil.Money.DB.logPosLe _ qq20 (@Real.exp_pos _) qq22) qq23 qq454 qq455 qq456 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) qq457 (HeckeWeil.Money.DB.mulScale 99 0 qq4)
        (HeckeWeil.Money.DB.powLog qq3 100) (HeckeWeil.Money.DB.powLog (P u) 90000) (Real.log_inv qq70) (Real.log_inv qq68) (HeckeWeil.Money.DB.powLog (P u) 88000) :);
        (HeckeWeil.Money.badPair _ _ qq46 (HeckeWeil.Money.protectCut _ qq52 qq458) :)
      exact qqq0 (Classical.byContradiction qq460)); intro h₁)
  have h₂ : b ≤ a := by linarith only [hx,hy,h,h₁,bevel_posV u]
  have hpq : p ≤ q := by
    rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (bevel_posV u)] at h₂
    exact_mod_cast h₂
  have hpx : 2*(x-y) ≤ (↑(q-p) : ℝ) * (4 * bevelV u) := by
    rw [Nat.cast_sub hpq]
    linarith only [ha,hb,hx,hy,h,h₁]
  refine ⟨h₂,hpq,(mul_le_mul_of_nonneg_left hpx (fund_posV _ hs).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by (set_option backward.isDefEq.respectTransparency false in
                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                       let qq3 := fundV u s * (4 * bevelV u)
                                       let qq4 : ℝ := Nat.cast (cellsV u)
                                       let qq5 := Real.log (Nat.cast (Param.r u.base))
                                       have qq6 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                       have qq16 := fun (qq7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq8 : HeckeWeil.Money.scale 10000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                         (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq7 :); have qq11 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _
                                         (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq8 :);
                                         have qq15 := (fun (qq9 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq13 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _
                                         (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq12 qq9 :); have qq14 := (HeckeWeil.Money.stepTT _ _ _ qq10 (HeckeWeil.Money.stepTT _ _ _ qq11 qq13) :);
                                         (HeckeWeil.Money.crash _ qq14 :) :); (HeckeWeil.Money.refuteLt _ _ qq15 :)
                                       have qq17 := HeckeWeil.Money.protectCut _ qq16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                       have qq18 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                         (HeckeWeil.Money.Bridge.dyadic _ _ _ qq6 2) HeckeWeil.Money.DB.onePos qq17
                                       have qq19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have qq20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                       have qq21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq20
                                       have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ qq21 (@HeckeWeil.Money.NormLemma.ti1' _)
                                       have qq23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq22
                                       let qq24 : ℝ := Nat.cast u.base.t
                                       have qq25 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq23) (HeckeWeil.Money.NormLemma.rr qq24)
                                       have qq26 := HeckeWeil.Money.Translate.yes _ _ qq25 (Param.t_big u.base)
                                       have qq27 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq26
                                       let qq29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq24)
                                       let qq30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq24
                                       have qq33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq29) _ (HeckeWeil.Money.payLeaf 0 1 qq30)
                                       have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq33
                                       have qq35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq30) _ (HeckeWeil.Money.payLeaf 1 1 qq29)
                                       have qq36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq35
                                       have qq41 := fun (qq28 : qq29 = qq30) (qq31 : qq29 ≤ qq5) => have qq37 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq34 qq36 (HeckeWeil.Money.flipEq _ _ qq28) :); have qq40 := (fun (qq32 : qq5 < qq30) =>
                                         have qq38 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq29 qq5 qq36 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq31)
                                         (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq30 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq34 qq32) :); (HeckeWeil.Money.crash _
                                         (HeckeWeil.Money.stepLT _ _ _ qq37 qq38) :) :); (HeckeWeil.Money.refuteLt _ _ qq40 :)
                                       have qq42 := HeckeWeil.Money.NormLemma.ticomm qq24 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq43 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq44 := HeckeWeil.Money.DB.rpPos _ qq24 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                       have qq45 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                       have qq46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                         (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq24 qq24 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq24)))
                                       have qq47 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq45 qq46) (Param.r_eq u.base)
                                       have qq48 := HeckeWeil.Money.DB.logPosLe _ _ qq44 (HeckeWeil.Money.flipEq _ _ qq47)
                                       have qq49 := HeckeWeil.Money.protectCut _ qq41 (HeckeWeil.Money.DB.rpLog _ _ _ qq42 qq43) qq48
                                       have qq50 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq5) (HeckeWeil.Money.DB.mulPP _ _ qq18 qq27) qq49
                                       let qq52 := HeckeWeil.Money.NormLemma.qp 99 0 * qq5
                                       have qq56 := fun (qq51 : qq52 ≤ 0) => have qq55 := (fun (qq53 : 0 < qq5) => have qq54 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq5) qq53 :);
                                         (HeckeWeil.Money.absurdLt _ _ qq54 qq51 :) :); (HeckeWeil.Money.refuteLt _ _ qq55 :)
                                       let qq58 := HeckeWeil.Money.scale 1 qq52
                                       let qq59 := HeckeWeil.Money.scale 100 qq5
                                       let qq63 := qq52 ^ 4
                                       let qq64 := qq63 * s
                                       let qq65 := Real.log qq64
                                       let qq66 := Real.log qq63
                                       let qq68 : ℝ := Nat.cast (rowsV u)
                                       let qq69 := qq68⁻¹
                                       let qq70 := qq69 * qq64
                                       let qq71 := Real.log qq70
                                       let qq72 := Real.log qq69
                                       let qq75 := HeckeWeil.Money.NormLemma.qp 799999999999999999999 0 * qq70
                                       let qq76 := Real.log qq75
                                       let qq80 := Real.log qq24
                                       let qq91 := qq52 ^ 70
                                       let qq92 := qq91 * qq68
                                       let qq93 := HeckeWeil.Money.NormLemma.qp 1 0 * qq92
                                       let qq97 := qq4⁻¹
                                       let qq98 := qq52 ^ 2000
                                       let qq99 := qq98 * s
                                       let qq100 := qq97 * qq99
                                       let qq104 := Real.log qq91
                                       let qq105 := Real.log qq52
                                       let qq108 := Real.log qq68
                                       let qq110 := Real.log qq98
                                       let qq113 := Real.log qq97
                                       let qq114 := Real.log qq4
                                       let qq116 := Real.log qq5
                                       let qq117 := HeckeWeil.Money.scale 19722240000 qq116
                                       have qq118 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq114)
                                       let qq119 := HeckeWeil.Money.scale 39444480000 (Real.log 1) + HeckeWeil.Money.scale 10240000 qq113
                                       have qq120 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq118)
                                       let qq121 := HeckeWeil.Money.scale 20480000000 qq105 + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                       let qq122 := HeckeWeil.Money.scale 10240000 qq110
                                       let qq123 := Real.log qq99
                                       let qq124 := HeckeWeil.Money.scale 10240000 qq123
                                       let qq125 := qq122 + qq124
                                       let qq126 := qq121 + qq125
                                       let qq127 := Real.log qq100
                                       let qq128 := HeckeWeil.Money.scale 10240000 qq127
                                       let qq129 := HeckeWeil.Money.scale 10240000 (Real.log s) + qq128
                                       let qq130 := HeckeWeil.Money.scale 10240000 qq72
                                       let qq131 := qq130 + HeckeWeil.Money.scale 10240000 qq108
                                       let qq132 := qq129 + qq131
                                       let qq133 := qq126 + qq132
                                       let qq134 := HeckeWeil.Money.scale 10240000 qq65
                                       let qq135 := HeckeWeil.Money.scale 10240000 qq66 + qq134
                                       let qq136 := HeckeWeil.Money.scale 10240000 qq71
                                       let qq137 := qq136 + HeckeWeil.Money.scale 10240000 qq76
                                       let qq138 := qq135 + qq137
                                       let qq139 := Real.log qq30
                                       let qq140 := HeckeWeil.Money.scale 19722240000 qq139
                                       let qq141 := HeckeWeil.Money.scale 19722240000 qq80
                                       let qq142 := qq140 + qq141
                                       let qq143 := HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 19722240000 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) + qq142
                                       let qq144 := qq138 + qq143
                                       let qq145 := HeckeWeil.Money.scale 10240000 qq104
                                       let qq146 := Real.log qq92
                                       let qq147 := HeckeWeil.Money.scale 10240000 qq146
                                       let qq148 := qq145 + qq147
                                       let qq149 := Real.log qq93
                                       let qq150 := HeckeWeil.Money.scale 10240000 qq149
                                       let qq151 := qq150 + HeckeWeil.Money.scale 19722240000 (Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                       let qq152 := qq148 + qq151 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))))
                                       let qq153 := qq144 + qq152
                                       have qq154 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq120)
                                       have qq155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39444480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq113)
                                       let qq156 := HeckeWeil.Money.scale 20480000 qq114
                                       let qq157 := qq156 + qq117
                                       have qq158 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq157 _ qq155)
                                       have qq159 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq158)
                                       have qq161 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (@HeckeWeil.Money.payLeft 20480000000 _ qq121 qq125 qq105 (@HeckeWeil.Money.payLeft 20480000000 _ _ _ qq105
                                         (@HeckeWeil.Money.payLeaf 0 20480000000 qq105)))
                                       let qq162 := HeckeWeil.Money.scale 20480000 qq113
                                       let qq163 := HeckeWeil.Money.scale 39444480000 (Real.log 1) + qq162 + qq157
                                       let qq164 := HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq163
                                       have qq165 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq161)
                                       let qq166 := HeckeWeil.Money.scale 0 qq105 + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                       have qq167 := HeckeWeil.Money.payScale 10240000 2000 (qq164 + (qq166 + qq125 + qq132) + qq153) (qq164 + qq133 + qq153) qq105 qq165
                                       have qq168 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (@HeckeWeil.Money.payRight 10240000 qq125 _ qq166 qq110 (@HeckeWeil.Money.payLeft 10240000 qq122 _ qq124 qq110
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 qq110)))
                                       have qq169 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq168)
                                       let qq171 := HeckeWeil.Money.scale 20480000 qq110 + qq124
                                       let qq172 := qq166 + qq171
                                       have qq173 := HeckeWeil.Money.payRight _ _ _ qq172 _ (@HeckeWeil.Money.payRight 10240000 _ qq131 qq129 qq72 (@HeckeWeil.Money.payLeft 10240000 _ qq130 _ qq72
                                         (@HeckeWeil.Money.payLeaf 0 10240000 qq72)))
                                       have qq174 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq173)
                                       have qq175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq72) _ (HeckeWeil.Money.payLeaf 0 10240000 qq108)
                                       have qq176 := HeckeWeil.Money.payRight _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq129 _ qq175)
                                       have qq177 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq176)
                                       have qq180 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (@HeckeWeil.Money.payLeft 10240000 _ qq135 qq137 qq66 (@HeckeWeil.Money.payLeft 10240000 _ _ qq134 qq66 (@HeckeWeil.Money.payLeaf 0 10240000 qq66)))
                                       let qq181 := HeckeWeil.Money.scale 0 qq108
                                       let qq182 := qq129 + (HeckeWeil.Money.scale 0 qq72 + qq181)
                                       let qq183 := qq164 + (qq172 + qq182)
                                       have qq184 := HeckeWeil.Money.payRight _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq152 _ qq180)
                                       have qq185 := HeckeWeil.Money.payLeft _ _ _ qq182 _ (@HeckeWeil.Money.payLeft 40960000 qq166 _ qq171 qq105 (@HeckeWeil.Money.payLeft 40960000 _ _ _ qq105 (@HeckeWeil.Money.payLeaf 0 40960000 qq105)))
                                       let qq186 := HeckeWeil.Money.scale 0 qq66 + qq134
                                       let qq187 := qq186 + qq137
                                       let qq188 := qq187 + qq143
                                       let qq189 := qq188 + qq152
                                       have qq190 := HeckeWeil.Money.payLeft _ _ _ qq189 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq185)
                                       let qq191 := qq164 + (HeckeWeil.Money.scale 40960000 qq105 + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq171 + qq182)
                                       have qq192 := HeckeWeil.Money.payScale 10240000 4 (qq183 + qq189) (qq191 + qq189) qq105 qq190
                                       have qq194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 10240000 _ qq148 qq151 qq104 (@HeckeWeil.Money.payLeft 10240000 _ qq145 qq147 qq104 (@HeckeWeil.Money.payLeaf 0 10240000 qq104)))
                                       have qq195 := HeckeWeil.Money.payRight _ _ _ qq191 _ (HeckeWeil.Money.payRight _ _ _ qq188 _ qq194)
                                       have qq196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 40960000 716800000 qq105)
                                       have qq197 := HeckeWeil.Money.payLeft _ _ _ qq182 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq196)
                                       let qq198 := HeckeWeil.Money.scale 0 qq104 + qq147
                                       let qq199 := qq188 + (qq198 + qq151 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                       have qq200 := HeckeWeil.Money.payLeft _ _ _ qq199 _ (HeckeWeil.Money.payRight _ _ _ qq164 _ qq197)
                                       let qq201 := HeckeWeil.Money.scale 757760000 qq105
                                       let qq202 := qq201 + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq171 + qq182
                                       let qq203 := qq164 + qq202 + qq199
                                       have qq204 := HeckeWeil.Money.payScale 10240000 70 (qq191 + qq199) qq203 qq105 qq200
                                       have qq206 := HeckeWeil.Money.payLeaf 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 197222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                       have qq207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq206
                                       have qq208 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq207)
                                       let qq209 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq163 + qq202
                                       let qq210 := qq209 + qq199
                                       have qq211 := HeckeWeil.Money.payScale 19722240000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq210 qq203 1
                                         (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq208)
                                       have qq212 := HeckeWeil.Money.payLeaf 19722240000 19722240000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                       have qq213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq212
                                       have qq214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq213
                                       have qq215 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq163 _ qq214)
                                       have qq216 := HeckeWeil.Money.payScale 19722240000 1 qq210
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 39444480000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq163 + qq202 + qq199)
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq215)
                                       have qq218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 19722240000 qq151 _ qq198 _ (@HeckeWeil.Money.payRight 19722240000 _ _ qq150 _
                                         (@HeckeWeil.Money.payLeaf 19722240000 19722240000 _)))
                                       have qq219 := HeckeWeil.Money.payRight _ _ _ qq209 _ (HeckeWeil.Money.payRight _ _ _ qq188 _ qq218)
                                       have qq222 := HeckeWeil.Money.payLeaf 39444480000 39424000000 (Real.log 1)
                                       have qq223 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq222)
                                       have qq224 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq223
                                       let qq225 := qq150 + HeckeWeil.Money.scale 39444480000 (Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                       let qq226 := qq198 + qq225
                                       let qq227 := qq226 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))))
                                       have qq228 := HeckeWeil.Money.payLeft _ _ _ (qq188 + qq227) _ (HeckeWeil.Money.payLeft _ _ _ qq202 _ qq224)
                                       have qq230 := HeckeWeil.Money.payLeaf 0 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0))
                                       have qq231 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq230
                                       have qq232 := HeckeWeil.Money.payRight _ _ _ qq187 _ (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq231)
                                       let qq233 := HeckeWeil.Money.scale 78868480000 (Real.log 1) + qq162 + qq157
                                       let qq234 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq233 + qq202
                                       have qq235 := HeckeWeil.Money.payRight _ _ _ qq234 _ (HeckeWeil.Money.payLeft _ _ _ qq227 _ qq232)
                                       have qq236 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                       have qq237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq236
                                       have qq238 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq237
                                       let qq239 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 19722240000 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) + qq142
                                       let qq240 := qq187 + qq239
                                       have qq241 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq238)
                                       let qq242 := qq240 + qq227
                                       let qq243 := qq240 + (qq226 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                       let qq244 := qq234 + qq243
                                       have qq245 := HeckeWeil.Money.payScale 10240000 1 (qq234 + qq242) qq244 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ qq234 _ qq241)
                                       have qq246 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
                                       have qq247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ qq246
                                       have qq248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq247
                                       have qq249 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq248)
                                       have qq250 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq245 (HeckeWeil.Money.payRight _ _ _ qq234 _ qq249)
                                       have qq252 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000 235520000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq252
                                       have qq254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq253
                                       have qq255 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq254)
                                       have qq256 := HeckeWeil.Money.payScale 10240000 23 qq244
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq233 + qq202 + qq243) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq243 _ qq255)
                                       have qq257 := HeckeWeil.Money.payLeaf 78868480000 10240000 (Real.log 1)
                                       have qq258 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq257)
                                       have qq259 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq258
                                       have qq260 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (HeckeWeil.Money.payLeft _ _ _ qq202 _ qq259)
                                       have qq262 := HeckeWeil.Money.payLeaf 19722240000 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                       have qq263 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq262
                                       have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq263
                                       have qq265 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq264)
                                       let qq266 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 78878720000 (Real.log 1) + qq162 + qq157) + qq202
                                       let qq267 := qq240 + (qq226 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19824640000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                       have qq268 := HeckeWeil.Money.payScale 10240000 10 (qq266 + qq242) (qq266 + qq267) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq266 _ qq265)
                                       have qq269 := HeckeWeil.Money.payLeaf 78878720000 10240000 (Real.log 1)
                                       have qq270 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq269)
                                       have qq271 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq270
                                       have qq272 := HeckeWeil.Money.payLeft _ _ _ qq267 _ (HeckeWeil.Money.payLeft _ _ _ qq202 _ qq271)
                                       have qq275 := HeckeWeil.Money.payLeaf 102400000 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                       have qq276 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq275
                                       have qq277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq276
                                       have qq278 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq277)
                                       let qq279 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 78888960000 (Real.log 1) + qq162 + qq157)
                                       let qq280 := qq279 + qq202
                                       let qq281 := qq240 + (qq226 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                       have qq282 := HeckeWeil.Money.payScale 19722240000 1 (qq280 + qq281) (qq280 + (qq240 + (qq226 + (HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19824640000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         (HeckeWeil.Money.payRight _ _ _ qq280 _ qq278)
                                       have qq283 := HeckeWeil.Money.payLeaf 0 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                       have qq284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19824640000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq283
                                       have qq285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq284
                                       have qq286 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq285)
                                       have qq287 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq282 (HeckeWeil.Money.payRight _ _ _ qq280 _ qq286)
                                       have qq288 := HeckeWeil.Money.payLeaf 19722240000 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                       have qq289 := HeckeWeil.Money.payLeft _ _ _ qq171 _ (HeckeWeil.Money.payRight _ _ _ qq201 _ qq288)
                                       have qq290 := HeckeWeil.Money.payRight _ _ _ qq279 _ (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq289)
                                       have qq292 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875482840000 39444480000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq292
                                       have qq294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq293
                                       let qq295 := HeckeWeil.Money.scale 59166720000 (Real.log 1) + qq162
                                       let qq296 := qq295 + qq157
                                       let qq297 := qq201 + HeckeWeil.Money.scale 39444480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq171
                                       let qq298 := qq297 + qq182
                                       have qq299 := HeckeWeil.Money.payLeft _ _ _ qq298 _ (HeckeWeil.Money.payLeft _ _ _ qq296 _ qq294)
                                       let qq300 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875482840000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq296
                                       let qq301 := qq300 + qq298
                                       have qq302 := HeckeWeil.Money.payScale 19722240000 2 (qq301 + qq281)
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq296 + qq298 + qq281) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq281 _ qq299)
                                       have qq303 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914927320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 19722240000 qq295 _ qq157 _ (@HeckeWeil.Money.payLeft 19722240000 _ _ qq162 _
                                         (@HeckeWeil.Money.payLeaf 59166720000 19722240000 _)))
                                       have qq304 := HeckeWeil.Money.payLeft _ _ _ qq281 _ (HeckeWeil.Money.payLeft _ _ _ qq298 _ qq303)
                                       have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq283
                                       have qq306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq305
                                       have qq307 := HeckeWeil.Money.payRight _ _ _ qq240 _ (HeckeWeil.Money.payRight _ _ _ qq226 _ qq306)
                                       have qq309 := HeckeWeil.Money.payLeft _ _ _ qq239 _ (@HeckeWeil.Money.payRight 10240000 _ qq137 qq186 qq76 (@HeckeWeil.Money.payRight 10240000 _ _ qq136 qq76
                                         (@HeckeWeil.Money.payLeaf 0 10240000 qq76)))
                                       let qq310 := qq226 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))))
                                       have qq311 := HeckeWeil.Money.payRight _ _ _ qq301 _ (HeckeWeil.Money.payLeft _ _ _ qq310 _ qq309)
                                       let qq312 := HeckeWeil.Money.scale 0 qq76
                                       have qq313 := HeckeWeil.Money.payLeft _ _ _ qq312 _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq71)
                                       have qq314 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq186 _ qq313)
                                       have qq315 := HeckeWeil.Money.payRight _ _ _ qq301 _ (HeckeWeil.Money.payLeft _ _ _ qq310 _ qq314)
                                       have qq316 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10240000 _ _ qq301 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq310 _ (@HeckeWeil.Money.payRight 10240000 qq239 qq143 _ _
                                         (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq231)))) qq315
                                       have qq318 := HeckeWeil.Money.payLeft _ _ _ qq181 _ (HeckeWeil.Money.payLeaf 0 10240000 qq72)
                                       let qq319 := qq130 + qq181
                                       have qq320 := HeckeWeil.Money.payRight 10240000 (HeckeWeil.Money.scale 0 qq72 + qq181) qq319 qq129 qq72 qq318
                                       have qq321 := HeckeWeil.Money.payRight _ _ _ qq300 _ (HeckeWeil.Money.payRight _ _ _ qq297 _ qq320)
                                       let qq322 := qq136 + qq312
                                       let qq323 := qq186 + qq322
                                       have qq324 := HeckeWeil.Money.payLeft _ _ _ (qq323 + qq143 + qq310) _ qq321
                                       have qq325 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (@HeckeWeil.Money.payLeft 10240000 qq186 _ qq322 qq65 (@HeckeWeil.Money.payRight 10240000 qq134 _ _ qq65
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 qq65)))
                                       let qq326 := qq129 + qq319
                                       let qq327 := qq300 + (qq297 + qq326)
                                       have qq328 := HeckeWeil.Money.payRight _ _ _ qq327 _ (HeckeWeil.Money.payLeft _ _ _ qq310 _ qq325)
                                       have qq332 := HeckeWeil.Money.payLeft _ _ _ qq322 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq134 qq66 (@HeckeWeil.Money.payLeaf 0 10240000 qq66))
                                       have qq333 := HeckeWeil.Money.payLeft _ _ _ qq310 _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq332)
                                       have qq334 := HeckeWeil.Money.payRight _ _ _ qq297 _ (@HeckeWeil.Money.payLeft 10240000 qq129 _ qq319 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq128 _ (@HeckeWeil.Money.payLeaf 10240000 10240000 _)))
                                       let qq335 := qq135 + qq322
                                       let qq336 := qq335 + qq143
                                       let qq337 := qq336 + qq310
                                       have qq338 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payRight _ _ _ qq300 _ qq334)
                                       have qq339 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq327 _ qq333) qq338
                                       have qq341 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875482840000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 19722240000 _ qq157 qq295 qq116 (@HeckeWeil.Money.payRight 19722240000 _ qq117 qq156 qq116
                                         (@HeckeWeil.Money.payLeaf 0 19722240000 qq116)))
                                       let qq342 := HeckeWeil.Money.scale 20480000 (Real.log s) + qq128 + qq319
                                       have qq343 := HeckeWeil.Money.payLeft _ _ _ (qq297 + qq342) _ qq341
                                       have qq344 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 19722240000 _ _ qq337 _ (@HeckeWeil.Money.payRight 19722240000 _ _ _ _
                                         (@HeckeWeil.Money.payLeft 19722240000 _ qq297 _ _ qq289))) (HeckeWeil.Money.payLeft _ _ _ qq337 _ qq343)
                                       have qq345 := HeckeWeil.Money.payLeft _ _ _ qq342 _ (@HeckeWeil.Money.payLeft 19722240000 _ qq121 qq171 qq105 (@HeckeWeil.Money.payLeft 19722240000 qq201 _ _ qq105
                                         (@HeckeWeil.Money.payLeaf 757760000 19722240000 qq105)))
                                       let qq346 := qq156 + HeckeWeil.Money.scale 0 qq116
                                       let qq347 := qq295 + qq346
                                       let qq348 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875482840000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq347
                                       have qq349 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payRight _ _ _ qq348 _ qq345)
                                       have qq351 := HeckeWeil.Money.payRight _ _ _ qq121 _ (@HeckeWeil.Money.payLeft 10240000 qq122 _ qq124 qq110 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq110))
                                       have qq352 := HeckeWeil.Money.payRight _ _ _ qq348 _ (HeckeWeil.Money.payLeft _ _ _ qq326 _ qq351)
                                       have qq353 := HeckeWeil.Money.payRight _ _ _ (qq121 + qq171) _ (@HeckeWeil.Money.payLeft 10240000 qq129 _ qq319 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq128 _
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 _)))
                                       have qq354 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payRight _ _ _ qq348 _ qq353)
                                       have qq355 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq337 _ qq352) qq354
                                       have qq356 := HeckeWeil.Money.payLeft _ _ _ qq326 _ (@HeckeWeil.Money.payRight 10240000 qq125 _ qq121 qq123 (@HeckeWeil.Money.payRight 10240000 qq124 _ qq122 qq123
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 qq123)))
                                       have qq357 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payRight _ _ _ qq348 _ qq356)
                                       have qq362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 10240000 _ qq198 qq225 qq146 (@HeckeWeil.Money.payRight 10240000 _ qq147 _ qq146 (@HeckeWeil.Money.payLeaf 0 10240000 qq146)))
                                       let qq363 := qq121 + (qq122 + HeckeWeil.Money.scale 20480000 qq123)
                                       let qq364 := qq348 + (qq363 + qq326)
                                       have qq365 := HeckeWeil.Money.payRight _ _ _ qq364 _ (HeckeWeil.Money.payRight _ _ _ qq336 _ qq362)
                                       let qq366 := HeckeWeil.Money.scale 0 qq146
                                       have qq367 := HeckeWeil.Money.payLeft _ _ _ qq366 _ (HeckeWeil.Money.payLeaf 0 10240000 qq104)
                                       have qq368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq225 _ qq367)
                                       have qq369 := HeckeWeil.Money.payRight _ _ _ qq364 _ (HeckeWeil.Money.payRight _ _ _ qq336 _ qq368)
                                       have qq370 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payLeaf 0 10240000 qq108)
                                       have qq371 := HeckeWeil.Money.payRight 10240000 qq319 qq131 qq129 qq108 qq370
                                       have qq372 := HeckeWeil.Money.payRight _ _ _ qq348 _ (HeckeWeil.Money.payRight _ _ _ qq363 _ qq371)
                                       let qq373 := qq145 + qq366
                                       have qq374 := HeckeWeil.Money.payLeft _ _ _ (qq336 + (qq373 + qq225 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq372
                                       have qq378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 10240000 _ qq225 qq373 qq149 (@HeckeWeil.Money.payLeft 10240000 _ qq150 _ qq149 (@HeckeWeil.Money.payLeaf 0 10240000 qq149)))
                                       let qq379 := qq363 + qq132
                                       have qq380 := HeckeWeil.Money.payRight _ _ _ (qq348 + qq379) _ (HeckeWeil.Money.payRight _ _ _ qq336 _ qq378)
                                       have qq381 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875482840000 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq381
                                       have qq383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq382
                                       have qq384 := HeckeWeil.Money.payLeft _ _ _ qq379 _ (HeckeWeil.Money.payLeft _ _ _ qq347 _ qq383)
                                       let qq385 := HeckeWeil.Money.scale 0 qq149
                                       let qq386 := qq385 + HeckeWeil.Money.scale 39444480000 (Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                       have qq387 := HeckeWeil.Money.payLeft _ _ _ (qq336 + (qq373 + qq386 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq384
                                       have qq388 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeaf 0 10240000 qq146)
                                       have qq389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq386 _ qq388)
                                       let qq390 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq347
                                       have qq391 := HeckeWeil.Money.payRight _ _ _ (qq390 + qq379) _ (HeckeWeil.Money.payRight _ _ _ qq336 _ qq389)
                                       have qq395 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 10240000 _ qq295 qq346 qq113 (@HeckeWeil.Money.payRight 10240000 _ qq162 _ qq113
                                         (HeckeWeil.Money.payLeaf 10240000 10240000 qq113)))
                                       let qq396 := qq148 + qq386
                                       let qq397 := qq396 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0))))
                                       let qq398 := qq336 + qq397
                                       have qq399 := HeckeWeil.Money.payLeft _ _ _ qq398 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq395)
                                       have qq400 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (@HeckeWeil.Money.payRight 10240000 qq125 _ qq121 qq123 (@HeckeWeil.Money.payRight 10240000 qq124 _ qq122 qq123
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 qq123)))
                                       have qq401 := HeckeWeil.Money.payLeft _ _ _ qq398 _ (HeckeWeil.Money.payRight _ _ _ qq390 _ qq400)
                                       have qq402 := HeckeWeil.Money.payRight _ _ _ qq126 _ (@HeckeWeil.Money.payLeft 10240000 qq129 _ qq131 qq127 (@HeckeWeil.Money.payRight 10240000 qq128 _ _ qq127
                                         (@HeckeWeil.Money.payLeaf 10240000 10240000 qq127)))
                                       let qq403 := HeckeWeil.Money.scale 59166720000 (Real.log 1) + HeckeWeil.Money.scale 10240000 qq113
                                       let qq404 := qq403 + qq346
                                       let qq405 := HeckeWeil.Money.scale 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404
                                       have qq406 := HeckeWeil.Money.payLeft _ _ _ qq398 _ (HeckeWeil.Money.payRight _ _ _ qq405 _ qq402)
                                       have qq410 := HeckeWeil.Money.payLeaf 0 19722240000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                       have qq411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0))) _ qq410
                                       let qq412 := HeckeWeil.Money.scale 0 qq80
                                       have qq413 := HeckeWeil.Money.payLeft _ _ _ (qq140 + qq412) _ qq411
                                       have qq414 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq335 _ qq413)
                                       let qq415 := qq126 + (HeckeWeil.Money.scale 10240000 (Real.log s) + HeckeWeil.Money.scale 20480000 qq127 + qq131)
                                       let qq416 := qq405 + qq415
                                       have qq417 := HeckeWeil.Money.payRight _ _ _ qq140 _ (HeckeWeil.Money.payLeaf 0 19722240000 qq80)
                                       have qq418 := HeckeWeil.Money.payRight 19722240000 (qq140 + qq412) qq142 (HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 19722240000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq80 qq417
                                       have qq419 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq335 _ qq418)
                                       have qq420 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq416 _ qq414) (HeckeWeil.Money.payRight _ _ _ qq416 _ qq419)
                                       have qq421 := HeckeWeil.Money.payLeaf 19722240000 19722240000 qq139
                                       have qq422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq412 _ qq421)
                                       have qq423 := HeckeWeil.Money.payLeft _ _ _ qq397 _ (HeckeWeil.Money.payRight _ _ _ qq335 _ qq422)
                                       have qq427 := HeckeWeil.Money.payLeaf 0 1366948454400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1
                                       have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq427
                                       have qq429 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq428)
                                       let qq430 := HeckeWeil.Money.scale 39444480000 qq139
                                       let qq431 := qq335 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq430 + qq412))
                                       let qq432 := qq431 + qq397
                                       let qq433 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404 + qq415 + qq432
                                       have qq434 := HeckeWeil.Money.payScale 197222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062987500156 6931 qq433 (qq416 + qq432) 1
                                         (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq429)
                                       have qq435 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875493080000 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875001560000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq436 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq435
                                       have qq437 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq436
                                       have qq438 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq437)
                                       let qq439 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3944448000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001259750494640000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404 + qq415 + qq432
                                       have qq440 := HeckeWeil.Money.payScale 197222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062987500156 10000 qq433 qq439 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq438)
                                       have qq442 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629966357910000 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629784136730000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq442
                                       have qq444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq443
                                       have qq445 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq444)
                                       let qq446 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629966357910000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404 + qq415 + qq432
                                       have qq447 := HeckeWeil.Money.payScale 197222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062978413673 10000 qq446 qq439 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq445)
                                       have qq448 := HeckeWeil.Money.payLeaf 0 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1
                                       have qq449 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629966357910000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq448
                                       have qq450 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq449)
                                       let qq451 := HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629966357910000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404 + qq415 + qq432
                                       have qq452 := HeckeWeil.Money.payScale 197222400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062978413673 6932 qq446 qq451 1
                                         (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq450)
                                       have qq454 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000 91110590000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq455 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq454
                                       have qq456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq455
                                       have qq457 := HeckeWeil.Money.payLeft _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq404 _ qq456)
                                       let qq458 := HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq404
                                       let qq459 := qq458 + qq415
                                       let qq460 := qq459 + qq432
                                       have qq461 := HeckeWeil.Money.payScale 4790000 19021 qq460 qq451 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq457)
                                       have qq462 := HeckeWeil.Money.payLeaf 102400000 19619840000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                       have qq463 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq462
                                       have qq464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ qq463
                                       have qq465 := HeckeWeil.Money.payRight _ _ _ qq431 _ (HeckeWeil.Money.payRight _ _ _ qq396 _ qq464)
                                       have qq466 := HeckeWeil.Money.payScale 4790000 4096 qq460 (qq459 + (qq431 + (qq396 + (HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                         (HeckeWeil.Money.payRight _ _ _ qq459 _ qq465)
                                       have qq468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 19722240000 _ qq386 qq148 _ (@HeckeWeil.Money.payRight 19722240000 _ _ qq385 _
                                         (@HeckeWeil.Money.payLeaf 19722240000 19722240000 _)))
                                       have qq469 := HeckeWeil.Money.payRight _ _ _ qq459 _ (HeckeWeil.Money.payRight _ _ _ qq431 _ qq468)
                                       have qq470 := HeckeWeil.Money.payRight _ _ _ qq430 _ (HeckeWeil.Money.payLeaf 0 19722240000 qq80)
                                       have qq471 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq470
                                       let qq472 := qq148 + (qq385 + HeckeWeil.Money.scale 19722240000 (Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                       have qq473 := HeckeWeil.Money.payLeft _ _ _ qq472 _ (HeckeWeil.Money.payRight _ _ _ qq335 _ qq471)
                                       have qq476 := HeckeWeil.Money.payRight _ _ _ qq135 _ (@HeckeWeil.Money.payRight 10240000 qq312 _ qq136 qq76 (@HeckeWeil.Money.payLeaf 0 10240000 qq76))
                                       have qq477 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq430 + qq141)) _ qq476
                                       let qq478 := qq458 + qq133
                                       have qq479 := HeckeWeil.Money.payRight _ _ _ qq478 _ (HeckeWeil.Money.payLeft _ _ _ qq472 _ qq477)
                                       have qq482 := HeckeWeil.Money.payRight 19722240000 qq142 (qq430 + qq141) (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0
                                         (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq139 (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq421)
                                       have qq483 := HeckeWeil.Money.payLeft _ _ _ qq472 _ (HeckeWeil.Money.payRight _ _ _ qq138 _ qq482)
                                       have qq484 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payLeaf 0 19722240000 qq116)
                                       have qq485 := HeckeWeil.Money.payRight 19722240000 qq404 (qq403 + qq157)
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq116 (HeckeWeil.Money.payRight _ _ _ qq403 _ qq484)
                                       let qq486 := qq138 + (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) + qq142) + qq472
                                       have qq487 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq485)
                                       have qq489 := HeckeWeil.Money.payLeaf 39444480000 19722240000 (Real.log 1)
                                       have qq490 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 qq113) _ qq489
                                       have qq491 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq157 _ qq490)
                                       have qq492 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq491)
                                       have qq493 := HeckeWeil.Money.payLeaf 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000 39444480000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                       have qq494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq493
                                       have qq495 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1) _ qq494
                                       let qq496 := qq119 + qq157
                                       have qq497 := HeckeWeil.Money.payLeft _ _ _ qq133 _ (HeckeWeil.Money.payLeft _ _ _ qq496 _ qq495)
                                       let qq498 := HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq496 + qq133
                                       have qq499 := HeckeWeil.Money.payScale 19722240000 2
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629875247320000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq496 + qq133 + qq486) (qq498 + qq486) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq486 _ qq497)
                                       have qq500 := HeckeWeil.Money.payRight _ _ _ qq498 _ (@HeckeWeil.Money.payLeft 19722240000 _ qq144 qq472 _ (@HeckeWeil.Money.payRight 19722240000 _ qq143 qq138 _
                                         (@HeckeWeil.Money.payLeft 19722240000 _ _ qq142 _ qq411)))
                                       have qq502 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 10240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 19722240000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 19722240000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 10240000 _ qq151 qq148 qq149 (@HeckeWeil.Money.payLeft 10240000 qq385 qq150 _ qq149 (@HeckeWeil.Money.payLeaf 0 10240000 qq149)))
                                       have qq503 := HeckeWeil.Money.payRight _ _ _
                                         (HeckeWeil.Money.scale 1367145676800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000436566363581236 1 + (HeckeWeil.Money.scale 19722240000
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1972224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629914691800000
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq119 + (HeckeWeil.Money.scale 10240000 qq114 + qq117)) + qq133) _ (HeckeWeil.Money.payRight _ _ _ qq144 _ qq502)
                                       have qq510 := fun (qq57 : qq58 = qq59 → qq29 = qq30 → 0 < qq52 → qq5 ≤ qq29 → 0 < qq30) (qq60 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) (qq61 : qq30 ≤ qq5) (qq62 : qq65 = qq66 + Real.log s) (qq67 : qq71 = qq72 + qq65) (qq73 : 0 < qq68) (qq74 : qq76 = Real.log
                                         (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0) + qq71) (qq77 : qq5 ≤ qq29) (qq78 : qq29 = qq30) (qq79 : Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq80) (qq81 : HeckeWeil.Money.scale 19021 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq82 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq83 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                         (HeckeWeil.Money.NormLemma.qp 3 0)) (qq84 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1)
                                         (qq85 : Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0) = HeckeWeil.Money.scale 23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq86 : Real.log
                                         (HeckeWeil.Money.NormLemma.qp 799999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
                                         (qq87 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq88 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                         (HeckeWeil.Money.NormLemma.qp 1 0))) (qq89 : Real.log 1 = 0) (qq90 : qq4 ≤ qq93) (qq94 : qq92 ≤ qq4) (qq95 : 0 < s) (qq96 : qq100 < qq75) (qq101 : Real.log (Real.exp
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                         (qq102 : HeckeWeil.Money.scale 1
                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                         (qq103 : qq104 = HeckeWeil.Money.scale 70 qq105) (qq106 : qq66 = HeckeWeil.Money.scale 4 qq105) (qq107 : qq72 = -qq108) (qq109 : qq110 = HeckeWeil.Money.scale 2000 qq105) (qq111 : qq58 = qq59)
                                         (qq112 : qq113 = -qq114) => have qq160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq154) qq159 (HeckeWeil.Money.flipEq _ _ qq112) :);
                                         have qq170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq167 qq169 (@HeckeWeil.Money.flipEq qq110 _ qq109) :); have qq178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq174 (HeckeWeil.Money.payNeg _ _ _ _ qq177)
                                         (HeckeWeil.Money.weakenEq _ _ qq107) :); have qq179 := (HeckeWeil.Money.stepLL _ _ _ qq160 (HeckeWeil.Money.stepLL _ _ _ qq170 qq178) :); have qq193 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq184 qq192
                                         (@HeckeWeil.Money.weakenEq qq66 _ qq106) :); have qq205 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq195 qq204 (@HeckeWeil.Money.weakenEq qq104 _ qq103) :);
                                         have qq217 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq211 qq216 (@HeckeWeil.Money.flipEq _ _ qq102) :); have qq220 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                         (HeckeWeil.Money.payLeft _ _ _ qq199 _ qq215) qq219 (@HeckeWeil.Money.flipEq _ _ qq101) :); have qq221 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq193 qq205)
                                         (HeckeWeil.Money.stepLL _ _ _ qq217 qq220) :); have qq229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 39424000000 _) qq228 (HeckeWeil.Money.flipEq _ _ qq89) :);
                                         have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq235 qq250 (@HeckeWeil.Money.weakenEq _ _ qq86) :); have qq261 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq234 _ qq249)
                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq256 qq260) (@HeckeWeil.Money.weakenEq _ _ qq85) :); have qq273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10240000 qq242 qq243 _ _ qq241)
                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq268 qq272) (@HeckeWeil.Money.weakenEq _ _ qq84) :); have qq274 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq229 qq251)
                                         (HeckeWeil.Money.stepLL _ _ _ qq261 qq273) :); have qq291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq287 (HeckeWeil.Money.payLeft _ _ _ qq281 _ qq290) (@HeckeWeil.Money.flipEq _ _ qq83) :);
                                         have qq308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq302 qq304) (HeckeWeil.Money.payRight _ _ _ qq301 _ qq307) (@HeckeWeil.Money.flipEq _ _ qq82) :);
                                         have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq311 qq316 (@HeckeWeil.Money.weakenEq qq76 _ qq74) :); have qq329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq315
                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq324 qq328) (@HeckeWeil.Money.weakenEq qq71 _ qq67) :); have qq330 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq291 qq308)
                                         (HeckeWeil.Money.stepLL _ _ _ qq317 qq329) :); have qq331 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq179 qq221) (HeckeWeil.Money.stepLL _ _ _ qq274 qq330) :);
                                         have qq340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq328 qq339 (@HeckeWeil.Money.weakenEq qq65 _ qq62) :); have qq441 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq434 qq440 qq88 :);
                                         have qq453 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq447 qq452 qq87 :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq461 qq466 qq81 :); have qq474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq469
                                         (HeckeWeil.Money.payRight _ _ _ qq459 _ qq473) qq79 :); have qq475 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq441 qq453) (HeckeWeil.Money.stepLL _ _ _ qq467 qq474) :);
                                         have qq501 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq492 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq499 qq500) qq60 :); have qq509 := (fun (qq115 : 0 < qq52) =>
                                         have qq350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq344 qq349 (@HeckeWeil.Money.flipEq qq105 _ (@HeckeWeil.Money.DB.mulLogP _ qq5 qq115)) :); have qq358 := (HeckeWeil.Money.DB.mulPP _ _
                                         (HeckeWeil.Money.DB.evenPos _ 2000 qq115) qq95 :); have qq359 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq358) :);
                                         have qq360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq355 qq357 qq359 :); have qq361 := (HeckeWeil.Money.stepLL _ _ _ qq340 (HeckeWeil.Money.stepLL _ _ _ qq350 qq360) :);
                                         have qq375 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 70 qq115) qq73 :); have qq376 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq375) :);
                                         have qq377 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq365 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq369 qq374) qq376 :); have qq392 := (HeckeWeil.Money.DB.Same.pos
                                         (HeckeWeil.Money.DB.scaleSame 1 0 qq92) qq375 :); have qq393 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq392) :); have qq394 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq380
                                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq387 qq391) qq393 :); have qq407 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq4) (HeckeWeil.Money.stepTL _ _ _ qq375 qq94) :);
                                         have qq408 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq407 qq358) :); have qq409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq399 qq401) qq406
                                         (HeckeWeil.Money.flipEq _ _ qq408) :); have qq424 := (HeckeWeil.Money.DB.mulLogP _ _ (qq57 qq111 qq78 qq115 qq77) :); have qq425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq420
                                         (HeckeWeil.Money.payRight _ _ _ qq416 _ qq423) (HeckeWeil.Money.flipEq _ _ qq424) :); have qq426 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq377 qq394)
                                         (HeckeWeil.Money.stepLL _ _ _ qq409 qq425) :); have qq480 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq407 qq358) qq96 :); have qq481 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                         (@HeckeWeil.Money.payLeft 10240000 _ qq459 _ qq127 (@HeckeWeil.Money.payRight 10240000 qq133 qq415 qq458 qq127 qq402)) qq479 qq480 :); have qq488 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                         (HeckeWeil.Money.payRight _ _ _ qq478 _ qq483) qq487 (@HeckeWeil.Money.Bridge.cmpLe _ qq30 qq139 (@HeckeWeil.Money.Bridge.right qq30) _ qq5 qq116 (HeckeWeil.Money.Bridge.right qq5)
                                         (qq57 qq111 qq78 qq115 qq77) qq61) :); have qq504 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ qq375 qq94) qq90 :); have qq505 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                         (@HeckeWeil.Money.payLeft 10240000 _ qq498 _ qq114 (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq120)) qq503 qq504 :); have qq506 := (HeckeWeil.Money.stepTL _ _ _
                                         (HeckeWeil.Money.stepTL _ _ _ qq481 qq488) (HeckeWeil.Money.stepLL _ _ _ qq501 qq505) :); have qq507 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq361 qq426)
                                         (HeckeWeil.Money.stepTT _ _ _ qq475 qq506) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq331 qq507) :) :); (HeckeWeil.Money.refuteLt _ _ qq509 :)
                                       let qq516 := HeckeWeil.Money.scale 0 qq52
                                       let qq517 := HeckeWeil.Money.scale 100 qq30
                                       let qq518 := qq517 + HeckeWeil.Money.scale 100 qq29
                                       let qq519 := qq59 + qq516 + qq518
                                       have qq520 := HeckeWeil.Money.payScale 1 1 qq519 (qq59 + qq58 + qq518) qq52 (@HeckeWeil.Money.payLeft 1 _ _ _ qq52 (@HeckeWeil.Money.payRight 1 _ qq58 qq59 qq52 (@HeckeWeil.Money.payLeaf 0 1 qq52)))
                                       let qq521 := HeckeWeil.Money.scale 200 qq5 + qq516
                                       have qq522 := HeckeWeil.Money.payScale 1 100 qq519 (qq521 + qq518) qq5 (@HeckeWeil.Money.payLeft 100 _ _ qq518 qq5 (@HeckeWeil.Money.payLeft 100 qq59 _ qq516 qq5
                                         (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                                       have qq524 := HeckeWeil.Money.payRight _ _ _ qq517 _ (HeckeWeil.Money.payLeaf 0 100 qq29)
                                       let qq525 := HeckeWeil.Money.scale 0 qq29
                                       have qq526 := HeckeWeil.Money.payLeft _ _ _ qq525 _ (HeckeWeil.Money.payLeaf 100 100 qq30)
                                       let qq528 := HeckeWeil.Money.scale 200 qq30 + qq525
                                       have qq529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq5) _ (HeckeWeil.Money.payLeaf 0 1 qq52)
                                       have qq535 := fun (qq511 : qq58 = qq59) (qq512 : qq29 = qq30) (qq513 : 0 < qq52) (qq514 : qq5 ≤ qq29) => have qq523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq520 qq522
                                         (HeckeWeil.Money.weakenEq _ _ qq511) :); have qq527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq521 _ qq524) (HeckeWeil.Money.payRight _ _ _ qq521 _ qq526)
                                         (HeckeWeil.Money.weakenEq _ _ qq512) :); have qq530 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (qq521 + qq528)) (HeckeWeil.Money.payLeft _ _ _ qq528 _ qq529) qq513 :);
                                         have qq531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq5 (@HeckeWeil.Money.payLeft 100 qq59 _ qq58 qq5 (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                                         (@HeckeWeil.Money.payRight 100 _ qq518 _ qq29 qq524) qq514 :); have qq534 := (fun (qq515 : qq30 ≤ 0) => have qq532 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq30 _
                                         (@HeckeWeil.Money.payRight 100 _ qq528 _ qq30 qq526) (@HeckeWeil.Money.payZero 100 _) qq515) qq531 :); have qq533 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq523 qq527)
                                         (HeckeWeil.Money.stepTL _ _ _ qq530 qq532) :); (HeckeWeil.Money.crash _ qq533 :) :); (HeckeWeil.Money.refuteLe _ _ qq534 :)
                                       have qq541 := fun (qq536 : 0 < qq70) (qq537 : 0 ≤ qq69) => have qq540 := (fun (qq538 : qq64 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq537 qq538) qq536 :);
                                         (HeckeWeil.Money.refuteLe _ _ qq540 :)
                                       have qq544 := HeckeWeil.Money.DB.scaleSame 799999999999999999999 0 qq70
                                       have qq547 := fun (qq542 : 0 < qq75) => have qq546 := (fun (qq543 : qq70 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np qq544 qq543) qq542 :); (HeckeWeil.Money.refuteLe _ _ qq546 :)
                                       have qq548 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq4)
                                       have qq549 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq4) qq548
                                       have qq550 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN qq52 1000) (HeckeWeil.Money.relax _ _ hs)
                                       have qq551 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq52 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                       have qq552 := HeckeWeil.Money.NormLemma.tr _ _ _ qq551 (HeckeWeil.Money.NormLemma.rpnat qq52 3)
                                       let qq553 := qq5 * 100
                                       have qq554 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq553 (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 4) qq552
                                       have qq555 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) qq554
                                       have qq556 := HeckeWeil.Money.NormLemma.tr _ _ _ qq555 (HeckeWeil.Money.NormLemma.ticomm s qq63)
                                       have qq557 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                       have qq558 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                       have qq559 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                       have qq560 := HeckeWeil.Money.NormLemma.tr _ _ _ qq557 (HeckeWeil.Money.NormLemma.tr _ _ _ qq558 qq559)
                                       have qq561 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) qq560
                                       have qq562 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq561
                                       have qq563 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                       have qq564 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ qq562 qq563)
                                       have qq565 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq564
                                       have qq566 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
                                       have qq567 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq565 qq566) (HeckeWeil.Money.NormLemma.rr qq69)
                                       have qq568 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 * qq69) _ (HeckeWeil.Money.Translate.rdiv (2 * C0) qq68) qq567
                                       have qq569 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq568
                                       have qq570 := HeckeWeil.Money.NormLemma.tr _ _ _ qq569 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ qq69) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq69 qq69
                                         (@HeckeWeil.Money.NormLemma.qp_mul 3 0 199999999999999999999 0 799999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr qq69)))
                                       have qq571 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq556 qq570
                                       have qq572 := HeckeWeil.Money.NormLemma.tr _ _ _ qq571 (@HeckeWeil.Money.NormLemma.tr _ _ qq75 (@HeckeWeil.Money.NormLemma.ticomm qq64 _) (@HeckeWeil.Money.NormLemma.tiass _ qq69 qq64))
                                       have qq573 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq553 _ qq52 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                       have qq574 := HeckeWeil.Money.NormLemma.tr _ _ _ qq573 (HeckeWeil.Money.NormLemma.rpnat qq52 1999)
                                       have qq575 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq553 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2000) qq574
                                       have qq576 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) qq575
                                       have qq577 := HeckeWeil.Money.NormLemma.tr _ _ _ qq576 (HeckeWeil.Money.NormLemma.ticomm s qq98)
                                       have qq578 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq577 (HeckeWeil.Money.NormLemma.rr qq97)
                                       have qq579 := HeckeWeil.Money.NormLemma.tr _ _ _ qq578 (HeckeWeil.Money.NormLemma.ticomm qq99 qq97)
                                       have qq580 := HeckeWeil.Money.NormLemma.tr _ (s * L u ^ 2000 * qq97) _ (HeckeWeil.Money.Translate.rdiv (widthV u s) qq4) qq579
                                       have qq581 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ qq572 qq580
                                       have qq584 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq68)
                                       have qq585 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq68) qq584
                                       have qq588 := HeckeWeil.Money.stepTL _ _ _ qq44 (HeckeWeil.Money.flipEq _ _ qq47)
                                       have qq589 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                         (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq45 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                       have qq590 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq589 (HeckeWeil.Money.NormLemma.rr (P u))
                                       have qq591 := HeckeWeil.Money.Translate.yes _ _ qq590 (@And.left _ _ (@P_bounds u))
                                       have qq592 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq588) qq591
                                       have qq593 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                       have qq594 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
                                       have qq595 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq593 qq594)
                                       have qq596 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq595
                                       have qq597 := HeckeWeil.Money.NormLemma.tr _ _ _ qq596 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
                                       have qq598 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) qq597
                                       have qq599 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq598 (HeckeWeil.Money.NormLemma.rr qq68)
                                       have qq600 := HeckeWeil.Money.Translate.yes _ _ qq599 (@And.left _ _ (@rows_boundsV u))
                                       have qq601 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq592) qq600
                                       have qq602 := HeckeWeil.Money.DB.logPosLe _ _ qq588 (HeckeWeil.Money.weakenEq _ _ qq47)
                                       have qq603 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                       have qq604 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
                                       have qq605 := HeckeWeil.Money.LogConst.splitLog 8388607 1 23 0 rfl
                                       have qq606 := HeckeWeil.Money.LogConst.splitLog 799999999999999999999 95367431640624 1 8388607 rfl
                                       have qq607 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq553 _ qq52 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                                         (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
                                       have qq608 := HeckeWeil.Money.NormLemma.tr _ _ _ qq607 (HeckeWeil.Money.NormLemma.rpnat qq52 69)
                                       have qq609 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq553 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) qq608
                                       have qq610 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq68) qq609
                                       have qq611 := HeckeWeil.Money.NormLemma.tr _ _ _ qq610 (HeckeWeil.Money.NormLemma.ticomm qq68 qq91)
                                       have qq612 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq611
                                       have qq613 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq612
                                       have qq614 := HeckeWeil.Money.Translate.yes _ _ qq613 (@And.right _ _ (@cells_boundsV u))
                                       have qq615 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                       have qq618 := fun (qq1 : ¬qq3 ≤ widthV u s / qq4) => have qq582 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq581 qq1) :); have qq583 := (HeckeWeil.Money.stepLT _ _ _
                                         (HeckeWeil.Money.DB.mulNN _ _ qq549 qq550) qq582 :); have qq586 := (HeckeWeil.Money.protectCut _ qq541 (HeckeWeil.Money.protectCut _ qq547 qq583) qq585 :);
                                         have qq587 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq547 qq583) :); have qq616 := (HeckeWeil.Money.protectCut _ qq510 (HeckeWeil.Money.protectCut _ qq535)
                                         (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq6 2) HeckeWeil.Money.DB.onePos qq17) qq49
                                         (HeckeWeil.Money.DB.mulLogP _ _ qq586) qq587 qq601 (HeckeWeil.Money.DB.mulLogP _ _ qq583) qq602 (HeckeWeil.Money.DB.rpLog _ _ _ qq42 qq43) (@HeckeWeil.Money.DB.logPosLe _ qq24
                                         (@Real.exp_pos _) qq26) qq603 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                         (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) qq604 qq605 qq606 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq614 (@HeckeWeil.Money.Translate.yes _ _
                                         (@HeckeWeil.Money.Translate.r_le _ qq4 qq92 qq4 qq611 (HeckeWeil.Money.NormLemma.rr qq4)) (@And.left _ _ (@cells_boundsV u))) hs qq582 (@Real.log_exp _) qq615 (HeckeWeil.Money.DB.powLog qq52 70)
                                         (HeckeWeil.Money.DB.powLog qq52 4) (Real.log_inv qq68) (HeckeWeil.Money.DB.powLog qq52 2000) (HeckeWeil.Money.DB.mulScale 99 0 qq5) (Real.log_inv qq4) :);
                                         (HeckeWeil.Money.badPair _ _ qq50 (HeckeWeil.Money.protectCut _ qq56 qq616) :)
                                       exact Classical.byContradiction qq618)) (by positivity)

variable {M : Type} (l : LayoutV u M)

include hm

private lemma gap_foilV (hs : 0 < s)
    {d : ℕ} [NeZero d] {L : FrameV D d} {g : u.Grid d → Gate} {rel}
    (he : ∀ a b, b ≤ a →
      c.MatchV L g rel (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u))
    {x y} (h : blurV u ≤ x-y)
    {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure)
    (hc : f.cost D.n ≤ fundV u s * (2*(x-y)))
    (hl : Paint.Sharp L.point rel (wet D.script f) (widthV u s) (fluxV u)) :
    gap ((t.act (L.twist g f)).map (cut (c.foilV m l) x)) (cut (c.foilV m l) y) ≤
      fluxV u + fluxV u + fluxV u := by
  have hxy : y ≤ x := sub_nonneg.mp (le_trans (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
                                                   have q3 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                   have q4 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                                   have q5 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q3 q4)
                                                   have q6 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q5
                                                   have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q6 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
                                                   have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q7
                                                   have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q8)
                                                   have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.ti1' ((P u ^ 88000)⁻¹))
                                                   have q11 := HeckeWeil.Money.Translate.r_le _ (blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q2 q10)
                                                   have q13 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (P u ^ 88000)) (HeckeWeil.Money.DB.evenNN (P u) 44000)
                                                   have q14 := fun (q1 : ¬0 ≤ blurV u) => have q12 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q11 q1) :); (HeckeWeil.Money.badPair _ _ q12 q13 :)
                                                   exact Classical.byContradiction q14)) h)
  rcases le_or_gt y (-C0) with hy|hy
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q1 := InCap.cut_top (@cap_foilV _ qi1 _ _ _ qi2 m s c M l) hy
     have q2 := @Tape.fullR (ActDataV.script D) S t
     have q3 := @instFThOfFlagTheory (Cut t.Reg) qi1
     have q4 := @congrArg _ Prop _ _ (fun _a => gap (Hom.map (t.act (FrameV.twist L g f)) (cut (foilV c m l) x)) _a ≤ fluxV u + fluxV u + fluxV u) q1
     have q5 := @le_top (Cut t.Reg) Cut.instValLat.toSemilatticeInf.toLE Cut.instBoundedOrder.toOrderTop (Hom.map (t.act (FrameV.twist L g f)) (cut (foilV c m l) x))
     have q6 := @congrArg _ Prop _ _ (fun _a => _a ≤ fluxV u + fluxV u + fluxV u) (gap_of_le q5)
     have q8 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (160 * A))
     have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 159) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q10 := HeckeWeil.Money.NormLemma.qp_mul 159 0 1999 0 319999 0 rfl
     have q11 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 160 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 160 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
     have q12 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q11
     have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q12 (HeckeWeil.Money.NormLemma.rpnat (P u) 319999)
     have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (160 * A)) q13
     have q15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q14)
     have q16 := HeckeWeil.Money.NormLemma.ti1' ((P u ^ 320000)⁻¹)
     have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q8 (HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16)
     have q18 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q17 q17
     have q19 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q18 q17
     have q20 := HeckeWeil.Money.Translate.r_le _ (fluxV u + fluxV u + fluxV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q19
     have q22 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (P u ^ 320000)) (HeckeWeil.Money.DB.evenNN (P u) 160000)
     have q23 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.addNN _ _ q22 q22) q22
     have q24 := fun (q7 : ¬0 ≤ fluxV u + fluxV u + fluxV u) => have q21 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q20 q7) :); (HeckeWeil.Money.badPair _ _ q21 q23 :)
     have q25 := Eq.mpr (_root_.id q6) (Classical.byContradiction q24)
     exact Eq.mpr (_root_.id q4) q25)
  rcases lt_or_ge C0 x with hx|hx
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q1 := InCap.cut_bot (@cap_foilV _ qi1 _ _ _ qi2 m s c M l) hx
     have q2 := @Tape.fullR (ActDataV.script D) S t
     have q3 := @instFThOfFlagTheory (Cut t.Reg) qi1
     have q4 := @congrArg _ Prop _ _ (fun _a => gap (Hom.map (t.act (FrameV.twist L g f)) _a) (cut (foilV c m l) y) ≤ fluxV u + fluxV u + fluxV u) q1
     have q5 := @Hom.map_bot t.catR t.Reg t.Reg (t.act (FrameV.twist L g f))
     have q6 := @congrArg _ Prop _ _ (fun _a => gap _a (cut (foilV c m l) y) ≤ fluxV u + fluxV u + fluxV u) q5
     have q7 := @bot_le (Cut t.Reg) Cut.instValLat.toSemilatticeInf.toLE Cut.instBoundedOrder.toOrderBot (cut (foilV c m l) y)
     have q8 := @congrArg _ Prop _ _ (fun _a => _a ≤ fluxV u + fluxV u + fluxV u) (gap_of_le q7)
     have q10 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (160 * A))
     have q11 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 159) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q12 := HeckeWeil.Money.NormLemma.qp_mul 159 0 1999 0 319999 0 rfl
     have q13 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 160 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 160 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q11 q12)
     have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q13
     have q15 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.rpnat (P u) 319999)
     have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (160 * A)) q15
     have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q16)
     have q18 := HeckeWeil.Money.NormLemma.ti1' ((P u ^ 320000)⁻¹)
     have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ q10 (HeckeWeil.Money.NormLemma.tr _ _ _ q17 q18)
     have q20 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q19 q19
     have q21 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q20 q19
     have q22 := HeckeWeil.Money.Translate.r_le _ (fluxV u + fluxV u + fluxV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q21
     have q24 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (P u ^ 320000)) (HeckeWeil.Money.DB.evenNN (P u) 160000)
     have q25 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.addNN _ _ q24 q24) q24
     have q26 := fun (q9 : ¬0 ≤ fluxV u + fluxV u + fluxV u) => have q23 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q22 q9) :); (HeckeWeil.Money.badPair _ _ q23 q25 :)
     have q27 := Eq.mpr (_root_.id q8) (Classical.byContradiction q26)
     exact Eq.mpr (_root_.id q4) (Eq.mpr (_root_.id q6) q27))
  obtain ⟨a,p,ex,-,ha,hx',-⟩ := c.taper_cutV hm l (hy.trans_le hxy) hx
  obtain ⟨b,q,ey,hq,hb,-,hy'⟩ := c.taper_cutV hm l hy (hxy.trans hx)
  obtain ⟨hab,hpq,hc'⟩ := c.taper_paymentV hs ha hb hx' hy' h
  rw [ex,ey]
  exact (he a b hab).gap_taper (rows_leV u) hpq hq hf hp (hc.trans hc') hl

variable (W : WorkshopV D s) (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)
    (hβ : ∀ z, |β z| ≤ u.r)
include hβ

set_option maxHeartbeats 4000000 in
private lemma formal_matchV :
    ∃ rel, Paint.Sharp (W.frameO J i axis).point rel (wet D.script (W.frameO J i axis).raw)
        (widthV u s) (fluxV u) ∧
      ∀ a b, b ≤ a →
        c.MatchV (W.frameO J i axis) (gatesV D.arena l (u.lvl_dvd _) β) rel
          (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u) := by
  have loc : (W.frameO J i axis).Localized 0 (widthV u s) (fluxV u) (radiusV u) :=
    FrameV.localized_formal J W.pos (W.both (some i)) rfl
      (u.j_sized D.large W.pos (some i)) (u.k_sized D.large W.pos) axis
  obtain ⟨rel,h₁,h₂⟩ := c.image_matchV hm _ (bins_dvdV u)
    (layoutPatternV D.arena l (u.lvl_dvd _) β) (C := u.X)
    (fun w => by show |(β (l.mark w) : ℝ)| ≤ u.r; exact_mod_cast hβ _) (x := 0) loc
  refine ⟨rel,h₁,fun a b hab => ?_⟩
  rw [PatternV.pos_zero] at h₂
  (suffices q0 : fractureV u (ParamV.D u) (X u) (radiusV u) ≤ fluxV u → MatchV c (WorkshopV.frameO W J i axis) (gatesV D.arena l (lvl_dvd u (some i)) β) rel (cut (photoV c m l) a) (cut (photoV c m l) b) (fluxV u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := P u ^ 320000
      let q3 := Real.log q2
      let q4 := Real.log q2⁻¹
      let q5 := HeckeWeil.Money.scale 32768000 q4
      have q6 := HeckeWeil.Money.payLeft _ _ _ q5 _ (HeckeWeil.Money.payLeaf 0 32768000 q3)
      have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log 1)) _ q6
      have q8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
      let q9 : ℝ := Nat.cast (Param.r u.base)
      let q10 := Real.log q9
      let q11 := HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1 + HeckeWeil.Money.scale 589824000000000 q10
      let q12 := Real.log (Nat.cast (R u))
      let q13 := HeckeWeil.Money.scale 4096000 q12
      let q14 := Real.log (P u)
      let q15 := q13 + HeckeWeil.Money.scale 16384000000000 q14
      let q16 := q11 + q15
      let q17 := P u ^ 4000000
      let q18 := Real.log q17
      let q19 := HeckeWeil.Money.scale 4096000 q18
      let q20 := q17⁻¹
      let q21 := Real.log q20
      let q22 := q19 + HeckeWeil.Money.scale 4096000 q21
      let q23 := q20 * q9
      let q24 := Real.log q23
      let q25 := HeckeWeil.Money.scale 4096000 q24
      let q26 : ℝ := Nat.cast u.dim
      let q27 := Nat.cast (R u) * q26
      let q28 := HeckeWeil.Money.scale 4096000 (Real.log q27)
      let q29 := HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q28
      let q30 := q25 + q29
      let q31 := Real.log q26
      let q32 : ℝ := Nat.cast (ParamV.D u)
      let q33 := q32⁻¹
      let q34 := HeckeWeil.Money.NormLemma.qp 2 0 * q33
      let q35 := q23 + q34
      let q36 := q35 * q27
      let q37 := Real.log q36
      let q38 := HeckeWeil.Money.scale 4096000 q37
      let q39 := HeckeWeil.Money.scale 4096000 q31 + q38
      let q40 := Real.log q35
      let q41 := HeckeWeil.Money.scale 4096000 q40
      let q42 := HeckeWeil.Money.NormLemma.qp 17 0 * q36
      let q43 := Real.log q42
      let q44 := HeckeWeil.Money.scale 4096000 q43
      let q45 := q44 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
      let q46 := q41 + q45
      let q47 := q39 + q46
      let q48 := q22 + q30 + q47
      have q49 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q8)
      let q50 := √q42
      let q51 := Real.log q50
      let q52 := HeckeWeil.Money.scale 8192000 q51
      let q53 := √q50
      let q54 := Real.log q53
      let q55 := HeckeWeil.Money.scale 16384000 q54
      let q56 := q52 + q55
      let q57 := Real.log q10
      let q58 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555760640000 q57
      let q59 := √q10
      let q60 := Real.log q59
      let q61 := HeckeWeil.Money.scale 16384000 q60
      let q62 := q56 + (q58 + q61)
      let q63 := q59⁻¹
      let q64 := Real.log q63
      let q65 := q63 * q10
      let q66 := HeckeWeil.Money.scale 16384000 (Real.log q65)
      let q67 := q53 * q65
      let q68 := Real.log q67
      let q69 := HeckeWeil.Money.scale 16384000 q68
      let q70 := HeckeWeil.Money.NormLemma.qp 1599 0 * q67
      let q71 := Real.log q70
      let q72 := HeckeWeil.Money.scale 16384000 q71
      let q73 := q72 + HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))
      let q74 := q69 + q73
      let q75 := HeckeWeil.Money.scale 16384000 q64 + q66 + q74
      let q76 := q62 + q75
      let q77 := √q70
      let q78 := Real.log q77
      let q79 := HeckeWeil.Money.scale 32768000 q78
      let q80 := q79 + HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q81 : ℝ := Nat.cast u.base.t
      let q82 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q81
      let q83 := Real.log q82
      let q84 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 q83
      let q85 := Real.log q81
      let q86 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 q85
      let q87 := Real.log (q9 ^ 100)
      let q88 := q86 + HeckeWeil.Money.scale 5898240000000 q87
      let q89 := q84 + q88
      let q90 := q80 + q89
      let q91 := q81 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
      let q92 := Real.log q91
      let q93 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425600000000000 q92
      let q94 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q93 + (HeckeWeil.Money.scale 16384000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))))
      let q95 := q90 + q94
      let q96 := q76 + q95
      let q97 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log 1) + (HeckeWeil.Money.scale 0 q3 + q5))
      have q98 := HeckeWeil.Money.payLeft _ _ _ q97 _ (@HeckeWeil.Money.payRight 10485760000000 q15 _ q11 q14 (@HeckeWeil.Money.payRight 10485760000000 _ _ q13 q14 (@HeckeWeil.Money.payLeaf 16384000000000 10485760000000 q14)))
      have q99 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q98)
      let q100 := q11 + (q13 + HeckeWeil.Money.scale 26869760000000 q14)
      have q101 := HeckeWeil.Money.payScale 32768000 320000 (q16 + q97 + q48 + q96) (q100 + q97 + q48 + q96) q14 q99
      have q102 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (P u) 320000)
      have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q49) q101 q102
      have q104 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 32768000 _ _ q96 q3 (@HeckeWeil.Money.payLeft 32768000 _ _ q48 q3 (@HeckeWeil.Money.payRight 32768000 q97 _ q100 q3 q8)))
      let q105 := HeckeWeil.Money.scale 32768000 q3
      have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payLeaf 32768000 32768000 q4)
      have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log 1)) _ q106
      have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q107
      have q109 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q108)
      have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ q104 (HeckeWeil.Money.payLeft _ _ _ q96 _ q109) (HeckeWeil.Money.flipEq _ _ (Real.log_inv q2))
      let q111 := q105 + HeckeWeil.Money.scale 65536000 q4
      let q112 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log 1) + q111
      let q113 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q112
      have q114 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 16384000000000 _ _ q11 q14 (@HeckeWeil.Money.payRight 16384000000000 _ _ q13 q14 (@HeckeWeil.Money.payLeaf 10485760000000 16384000000000 q14)))
      have q115 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q114)
      let q116 := HeckeWeil.Money.scale 10485760000000 q14
      let q117 := q13 + q116
      let q118 := q11 + q117 + q113
      have q119 := HeckeWeil.Money.payScale 4096000 4000000 (q118 + q48 + q96) (q100 + q113 + q48 + q96) q14 q115
      have q120 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payLeft 4096000 q22 _ q30 q18 (@HeckeWeil.Money.payLeft 4096000 q19 _ _ q18 (@HeckeWeil.Money.payLeaf 4096000 4096000 q18)))
      have q121 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q120)
      have q122 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 4000000)
      have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 q18) _ (HeckeWeil.Money.payLeaf 0 4096000 q21)
      have q124 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q123)
      have q125 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q124)
      have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q21) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q18)
      have q127 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q126)
      have q128 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q127)
      have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ q125 (HeckeWeil.Money.payNeg _ _ _ _ q128) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q17))
      have q130 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q121 q122) q129
      have q131 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q103 q110) q130
      have q132 := HeckeWeil.Money.payRight _ _ _ q62 _ (@HeckeWeil.Money.payLeft 16384000 _ _ q74 q64 (@HeckeWeil.Money.payLeft 16384000 _ _ q66 q64 (@HeckeWeil.Money.payLeaf 0 16384000 q64)))
      let q133 := q19 + HeckeWeil.Money.scale 0 q21
      let q134 := q133 + q30
      let q135 := q134 + q47
      let q136 := q118 + q135
      have q137 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q132)
      let q138 := HeckeWeil.Money.scale 0 q64 + q66
      let q139 := q138 + q74
      have q140 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 16384000 _ _ q56 q60 (@HeckeWeil.Money.payRight 16384000 _ q61 q58 q60 (@HeckeWeil.Money.payLeaf 0 16384000 q60)))
      have q141 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q140)
      have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ q137 (HeckeWeil.Money.payNeg _ _ _ _ q141) (@HeckeWeil.Money.weakenEq q64 _ (@Real.log_inv q59))
      have q143 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payLeft 589824000000000 _ q11 q117 q10 (@HeckeWeil.Money.payRight 589824000000000 _ _ _ q10 (@HeckeWeil.Money.payLeaf 0 589824000000000 q10)))
      let q144 := HeckeWeil.Money.scale 0 q60
      let q145 := q58 + q144
      let q146 := q56 + q145
      let q147 := q146 + q139
      let q148 := q147 + q95
      have q149 := HeckeWeil.Money.payLeft _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q143)
      let q150 := HeckeWeil.Money.scale 0 q10
      let q151 := HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1 + q150 + q117 + q113 + q135
      have q152 := HeckeWeil.Money.payScale 5898240000000 100 (q151 + q148) (q136 + q148) q10 q149
      have q153 := HeckeWeil.Money.payRight _ _ _ q80 _ (@HeckeWeil.Money.payRight 5898240000000 q88 _ q84 q87 (@HeckeWeil.Money.payRight 5898240000000 _ _ q86 q87 (@HeckeWeil.Money.payLeaf 5898240000000 5898240000000 q87)))
      have q154 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q153)
      have q155 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q9 100)
      have q156 := HeckeWeil.Money.payLe _ _ _ _ _ _ q152 (HeckeWeil.Money.payRight _ _ _ q151 _ q154) q155
      have q157 := HeckeWeil.Money.payLeaf 1391098165418333619568887945881524223915828169863438335716106239999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 200706703999182458457493571761870469472778555744255999959040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q158 := HeckeWeil.Money.payLeft _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q157)
      have q159 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q158)
      let q160 := HeckeWeil.Money.scale 11796480000000 q87
      let q161 := q86 + q160
      let q162 := q84 + q161
      let q163 := q80 + q162
      let q164 := q147 + (q163 + q94)
      let q165 := HeckeWeil.Money.scale 1391098165418333619568887945881524223915828169863438335716106239999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1 + q150
      let q166 := q165 + q117
      let q167 := q166 + q113 + q135
      let q168 := q167 + q164
      have q169 := HeckeWeil.Money.payScale 20070670399918245845749357176187046947277855574425599995904000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q168 (q151 + q164) 1
        (HeckeWeil.Money.payLeft _ _ _ q164 _ q159)
      have q170 := HeckeWeil.Money.payLeaf 20070670399918245845749357176187046947277855574425599995904000 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q170
      have q172 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q171)
      have q173 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q172)
      have q174 := HeckeWeil.Money.payScale 20070670399918245845749357176187046947277855574425599995904000 1 q168 (q166 + (HeckeWeil.Money.scale 40141340799836491691498714352374093894555711148851199991808000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q112) + q135 + q164) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q173
      have q175 := HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q174 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      have q176 := HeckeWeil.Money.payLeaf 20070670399918245845749357176187046947277855574425599995904000 20070670399918245845749357176187046947277855574425599995904000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q177 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000
        (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q176)
      have q178 := HeckeWeil.Money.payRight _ _ _ q147 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q177)
      have q179 := HeckeWeil.Money.payLe _ _ _ _ _ _ q173 (HeckeWeil.Money.payRight _ _ _ q167 _ q178) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
      have q180 := HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555723776000 (Real.log 1)
      have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q180)
      have q182 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q181)
      let q183 := HeckeWeil.Money.scale 40141340799836491691498714352374093894555711148851199991808000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q93
      let q184 := q163 + (q183 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8 0)))))
      have q185 := HeckeWeil.Money.payLeft _ _ _ (q147 + q184) _ q182
      have q186 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 200706703999182458457493571761870469472778555723776000 _) q185 (HeckeWeil.Money.flipEq _ _ Real.log_one)
      have q187 := HeckeWeil.Money.stepLL _ _ _ q175 (HeckeWeil.Money.stepLL _ _ _ q179 q186)
      have q188 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q142 q156) q187
      have q189 := HeckeWeil.Money.payLeaf 0 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))
      have q190 := HeckeWeil.Money.payRight _ _ _ q69 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q189)
      have q191 := HeckeWeil.Money.payRight _ _ _ q146 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q190)
      let q192 := HeckeWeil.Money.scale 401413407998364916914987143523740938945557111468032000 (Real.log 1) + q111
      let q193 := q166 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192) + q135
      have q194 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q191)
      have q195 := HeckeWeil.Money.payLeaf 16384000 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _ q195
      have q197 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q183 _ q196)
      let q198 := q138 + (q69 + (q72 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))))
      let q199 := q146 + q198
      have q200 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q197)
      let q201 := q163 + (q183 + (HeckeWeil.Money.scale 32768000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8 0)))))
      let q202 := q199 + q201
      let q203 := q193 + q202
      have q204 := HeckeWeil.Money.payScale 16384000 1 (q193 + (q199 + q184)) q203 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q200
      have q205 := HeckeWeil.Money.payLeaf 16384000 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
      have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _ q205
      have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q206
      have q208 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q183 _ q207)
      have q209 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q208)
      have q210 := HeckeWeil.Money.payLe _ _ _ _ _ _ q194 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 q209) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 1599 24 1 63 rfl))
      have q211 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000 98304000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))
      have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q211
      have q213 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q212)
      have q214 := HeckeWeil.Money.payLeft _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q213)
      have q215 := HeckeWeil.Money.payScale 16384000 6 q203 (q166 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517857034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192) + q135 + q202) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q214
      have q216 := HeckeWeil.Money.payLeaf 401413407998364916914987143523740938945557111468032000 16384000 (Real.log 1)
      have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517857034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q216)
      have q218 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q217)
      have q219 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q215 (HeckeWeil.Money.payLeft _ _ _ q202 _ q218)
      have q220 := HeckeWeil.Money.payLe _ _ _ _ _ _ q209 q219 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl))
      have q221 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 4096000 _ q45 q41 _ (@HeckeWeil.Money.payRight 4096000 _ _ q44 _ (@HeckeWeil.Money.payLeaf 0 4096000 _)))
      let q222 := HeckeWeil.Money.scale 401413407998364916914987143523740938945557111484416000 (Real.log 1) + q111
      let q223 := q166 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517857034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q222)
      have q224 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q221)
      have q225 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517857034000 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))
      have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
      have q227 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q222 _ q226)
      let q228 := q41 + (q44 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0)))
      let q229 := q39 + q228
      let q230 := q134 + q229
      have q231 := HeckeWeil.Money.payLeft _ _ _ q202 _ (HeckeWeil.Money.payLeft _ _ _ q230 _ q227)
      let q232 := q166 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517861130000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q222)
      let q233 := q232 + q230
      let q234 := q233 + q202
      have q235 := HeckeWeil.Money.payScale 4096000 1 (q223 + q230 + q202) q234 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q231
      have q236 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))
      have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q236
      have q238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 32768000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q237
      have q239 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q183 _ q238)
      have q240 := HeckeWeil.Money.payRight _ _ _ q233 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q239)
      have q241 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q202 _ q224) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q235 q240) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 17 1 1 8 rfl))
      have q242 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 8192000 q29 _ q25 _ (@HeckeWeil.Money.payLeft 8192000 _ _ q28 _ (@HeckeWeil.Money.payLeaf 8192000 8192000 _)))
      have q243 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q242)
      let q244 := HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q28
      let q245 := q133 + (q25 + q244) + q229
      have q246 := HeckeWeil.Money.payScale 4096000 2 q234 (q232 + q245 + q202) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payLeft _ _ _ q202 _ q243)
      have q247 := HeckeWeil.Money.payLeaf 401413407998364916914987143523740938945557111484416000 4096000 (Real.log 1)
      have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517861130000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q247)
      have q249 := HeckeWeil.Money.payLeft _ _ _ q245 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q248)
      have q250 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q246 (HeckeWeil.Money.payLeft _ _ _ q202 _ q249)
      have q251 := HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q250 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 8 2 2 0 rfl))
      have q252 := HeckeWeil.Money.payLeft _ _ _ q198 _ (@HeckeWeil.Money.payLeft 16384000 _ q56 q145 q54 (@HeckeWeil.Money.payRight 16384000 _ q55 q52 q54 (@HeckeWeil.Money.payLeaf 0 16384000 q54)))
      let q253 := HeckeWeil.Money.scale 401413407998364916914987143523740938945557111488512000 (Real.log 1) + q111
      let q254 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517861130000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q253
      let q255 := q166 + q254
      let q256 := q255 + q245
      have q257 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q252)
      let q258 := HeckeWeil.Money.scale 0 q54
      have q259 := HeckeWeil.Money.payScale 8192000 2 (q256 + (q52 + q258 + q145 + q198 + q201)) (q256 + q202) q54 q257
      have q260 := HeckeWeil.Money.payLeft _ _ _ q198 _ (@HeckeWeil.Money.payLeft 8192000 _ _ q145 q51 (@HeckeWeil.Money.payLeft 8192000 q52 _ q258 q51 (@HeckeWeil.Money.payLeaf 8192000 8192000 q51)))
      have q261 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q260)
      have q262 := HeckeWeil.Money.payLe _ _ _ _ _ _ q259 q261 (@HeckeWeil.Money.weakenEq _ q51 (@HeckeWeil.Money.DB.sqrtLog q50 (@Real.sqrt_nonneg q42)))
      have q263 := HeckeWeil.Money.stepLL _ _ _ q241 (HeckeWeil.Money.stepLL _ _ _ q251 q262)
      have q264 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q210 q220) q263
      have q265 := HeckeWeil.Money.payLeaf 0 20070670399918245845749357176187046947277855574425600000000000 q92
      have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40141340799836491691498714352374093894555711148851199991808000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q265
      have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 32768000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000
        (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)))) _ q266
      let q268 := HeckeWeil.Money.scale 16384000 q51
      let q269 := q268 + q258 + q145
      let q270 := q269 + q198
      have q271 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q267)
      let q272 := HeckeWeil.Money.scale 0 q92
      let q273 := HeckeWeil.Money.scale 40141340799836491691498714352374093894555711148851199991808000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q272
      let q274 := q273 + (HeckeWeil.Money.scale 32768000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8 0))))
      let q275 := q256 + (q270 + (q163 + q274))
      have q276 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744256000 100000000 q275 (q256 + (q270 + q201)) q92 (HeckeWeil.Money.payRight _ _ _ q256 _ q271)
      have q277 := HeckeWeil.Money.payRight _ _ _ q80 _ (@HeckeWeil.Money.payRight 200706703999182458457493571761870469472778555744256000 q161 _ q84 q85
        (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555744256000 q86 _ q160 q85
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555744256000 q85)))
      have q278 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payLeft _ _ _ q274 _ q277)
      let q279 := q84 + (HeckeWeil.Money.scale 401413407998364916914987143523740938945557111488512000 q85 + q160)
      let q280 := q80 + q279 + q274
      let q281 := q270 + q280
      have q282 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744256000 1 q275 (q256 + q281) q85 (HeckeWeil.Money.payRight _ _ _ q256 _ q278)
      have q283 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q81)
      have q284 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q283)
      have q285 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 4096000 _ q244 q25 _ (@HeckeWeil.Money.payRight 4096000 _ q28 _ _ (@HeckeWeil.Money.payLeaf 0 4096000 _)))
      have q286 := HeckeWeil.Money.payRight _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q285)
      have q287 := HeckeWeil.Money.payLeft _ _ _ q254 _ (@HeckeWeil.Money.payRight 4096000 q117 _ q165 q12 (@HeckeWeil.Money.payLeft 4096000 q13 _ q116 q12 (@HeckeWeil.Money.payLeaf 4096000 4096000 q12)))
      let q288 := HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 0 (Real.log q27)
      let q289 := q133 + (q25 + q288)
      have q290 := HeckeWeil.Money.payLeft _ _ _ (q289 + q229) _ q287
      have q291 := HeckeWeil.Money.payRight _ _ _ q289 _ (@HeckeWeil.Money.payLeft 4096000 q39 _ q228 q31 (@HeckeWeil.Money.payLeft 4096000 _ _ q38 q31 (@HeckeWeil.Money.payLeaf 4096000 4096000 q31)))
      let q292 := HeckeWeil.Money.scale 8192000 q12 + q116
      let q293 := q165 + q292 + q254
      have q294 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payRight _ _ _ q293 _ q291)
      have q295 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q290) q294
      have q296 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
      have q297 := HeckeWeil.Money.Translate.yes _ _ q296 (And.right (@And.right _ _ (@R_bounds u)))
      have q298 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q297
      have q299 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q26)
      have q300 := HeckeWeil.Money.Translate.yes _ _ q299 (And.left (dim_bounds u))
      have q301 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q300
      have q302 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q298 q301)
      have q303 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q286) q295 (HeckeWeil.Money.weakenEq _ _ q302)
      have q304 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q276 q282 q284) q303
      have q305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))) _ (HeckeWeil.Money.payLeaf 0 16384000 q71)
      have q306 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q305)
      have q307 := HeckeWeil.Money.payLeft _ _ _ q280 _ (HeckeWeil.Money.payRight _ _ _ q269 _ q306)
      let q308 := HeckeWeil.Money.scale 8192000 q31 + q38
      let q309 := q293 + (q289 + (q308 + q228))
      let q310 := HeckeWeil.Money.scale 0 q71
      have q311 := HeckeWeil.Money.payRight _ _ _ q69 _ (HeckeWeil.Money.payRight _ _ _ q310 _ q189)
      have q312 := HeckeWeil.Money.payRight _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q311)
      have q313 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q280 _ q312)
      let q314 := q310 + HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))
      have q315 := HeckeWeil.Money.payLeft _ _ _ q314 _ (HeckeWeil.Money.payLeaf 16384000 16384000 q68)
      have q316 := HeckeWeil.Money.payRight _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q315)
      have q317 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q280 _ q316)
      have q322 := fun (q318 : 0 < q77) => have q321 := (fun (q319 : q70 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q319) q318 :); (HeckeWeil.Money.refuteLe _ _ q321 :)
      have q323 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q2) (HeckeWeil.Money.DB.evenNN (P u) 160000)
      have q324 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q10 q10 (@HeckeWeil.Money.NormLemma.qp_nat 1)
        (@HeckeWeil.Money.NormLemma.rr q10))) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q10) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q10 q10 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 1 0 199 0 rfl)
        (@HeckeWeil.Money.NormLemma.rr q10)))
      have q325 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 17) (HeckeWeil.Money.NormLemma.rr q26)
      have q326 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q325 (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
      have q327 := HeckeWeil.Money.NormLemma.tr _ _ _ q326 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q26 _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q27 (@HeckeWeil.Money.NormLemma.rr _)
        (@HeckeWeil.Money.NormLemma.ticomm q26 _)))
      have q328 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (2000 * A))
      have q329 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2000 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 2000 A) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@HeckeWeil.Money.NormLemma.qp_nat 1999) (@HeckeWeil.Money.NormLemma.qp_nat 1999)) (@HeckeWeil.Money.NormLemma.qp_mul 1999 0 1999 0 3999999 0 rfl))
      have q330 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q329
      have q331 := HeckeWeil.Money.NormLemma.tr _ _ _ q330 (HeckeWeil.Money.NormLemma.rpnat (P u) 3999999)
      have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (2000 * A)) q331
      have q333 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q332)
      have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ q333 (HeckeWeil.Money.NormLemma.ti1' q20)
      have q335 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.tr _ _ _ q328 q334)
      have q336 := HeckeWeil.Money.NormLemma.tr _ _ _ q335 (HeckeWeil.Money.NormLemma.ticomm q9 q20)
      have q337 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.rr q33)
      have q338 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 3 q32) q337
      have q339 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q336 q338
      have q340 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q327 q339
      have q341 := HeckeWeil.Money.NormLemma.tr _ _ _ q340 (@HeckeWeil.Money.NormLemma.tr _ _ q42 (@HeckeWeil.Money.NormLemma.tiass _ q27 q35) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q36 (@HeckeWeil.Money.NormLemma.rr _)
        (@HeckeWeil.Money.NormLemma.ticomm q27 q35)))
      have q342 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q341)
      have q343 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q324 q342
      have q344 := HeckeWeil.Money.NormLemma.tr _ _ _ q343 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q10 q53) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
        (@HeckeWeil.Money.NormLemma.ticomm q10 q53)))
      have q345 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q63) q344
      have q346 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 199 0)
      have q347 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q346 (@HeckeWeil.Money.NormLemma.tr _ _ q67 (@HeckeWeil.Money.NormLemma.tiass q53 q10 q63) (@HeckeWeil.Money.NormLemma.co₂ _ q53 q53 _ q65
        (@HeckeWeil.Money.NormLemma.rr q53) (@HeckeWeil.Money.NormLemma.ticomm q10 q63)))
      have q348 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q63) q347
      have q349 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q63 _) q348
      have q350 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.tr _ _ _ q345 q349)
      have q351 := HeckeWeil.Money.NormLemma.tr _ _ _ q350 (@HeckeWeil.Money.NormLemma.tr _ _ q70 (@HeckeWeil.Money.NormLemma.tiass' _ _ q67) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q67 q67
        (@HeckeWeil.Money.NormLemma.qp_mul 7 0 199 0 1599 0 rfl) (@HeckeWeil.Money.NormLemma.rr q67)))
      have q352 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (160 * A))
      have q353 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 159) (HeckeWeil.Money.NormLemma.qp_nat 1999)
      have q354 := HeckeWeil.Money.NormLemma.qp_mul 159 0 1999 0 319999 0 rfl
      have q355 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 160 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 160 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q353 q354)
      have q356 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q355
      have q357 := HeckeWeil.Money.NormLemma.tr _ _ _ q356 (HeckeWeil.Money.NormLemma.rpnat (P u) 319999)
      have q358 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (160 * A)) q357
      have q359 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q358)
      have q360 := HeckeWeil.Money.NormLemma.tr _ _ _ q359 (HeckeWeil.Money.NormLemma.ti1' (q2⁻¹))
      have q361 := HeckeWeil.Money.Translate.r_le (fractureV u (ParamV.D u) (X u) (radiusV u)) (fluxV u) _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q351) (HeckeWeil.Money.NormLemma.tr _ _ _ q352 q360)
      have q366 := HeckeWeil.Money.payLeft _ _ _ q274 _ (@HeckeWeil.Money.payLeft 32768000 _ q80 q279 q78 (@HeckeWeil.Money.payLeft 32768000 _ q79 _ q78 (@HeckeWeil.Money.payLeaf 0 32768000 q78)))
      let q367 := HeckeWeil.Money.scale 32768000 q68
      let q368 := q269 + (q138 + (q367 + q314))
      have q369 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q368 _ q366)
      let q370 := HeckeWeil.Money.scale 0 q78
      let q371 := q370 + HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q372 := q371 + q279 + q274
      have q373 := HeckeWeil.Money.payScale 16384000 2 (q309 + (q368 + q372)) (q309 + (q368 + q280)) q78 q369
      have q374 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))) _ (HeckeWeil.Money.payLeaf 0 16384000 q71)
      have q375 := HeckeWeil.Money.payRight 16384000 q314 q73 q367 q71 q374
      have q376 := HeckeWeil.Money.payRight 16384000 (q367 + q314) (q367 + q73) q138 q71 q375
      have q377 := HeckeWeil.Money.payLeft _ _ _ q372 _ (HeckeWeil.Money.payRight _ _ _ q269 _ q376)
      have q379 := HeckeWeil.Money.payLeft _ _ _ q372 _ (@HeckeWeil.Money.payRight 16384000 q139 _ q269 q68 (@HeckeWeil.Money.payRight 16384000 q74 _ q138 q68 (@HeckeWeil.Money.payLeft 16384000 q69 q367 q73 q68
        (HeckeWeil.Money.payLeaf 16384000 16384000 q68))))
      have q380 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payLeft 16384000 _ _ q145 q54 (@HeckeWeil.Money.payRight 16384000 q258 q55 q268 q54 (@HeckeWeil.Money.payLeaf 0 16384000 q54)))
      have q381 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q380)
      let q382 := q268 + q55
      let q383 := q382 + q145
      have q384 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payLeft 16384000 q138 _ q74 _ (@HeckeWeil.Money.payRight 16384000 q66 _ _ _ (@HeckeWeil.Money.payLeaf 16384000 16384000 _)))
      have q385 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q384)
      have q390 := fun (q386 : 0 < q70) => have q389 := (fun (q387 : q67 ≤ 0) => have q388 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1599 0 q67) q387 :); (HeckeWeil.Money.absurdLe _ _ q388 q386 :) :);
        (HeckeWeil.Money.refuteLe _ _ q389 :)
      have q396 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payLeft 16384000 q138 _ q74 q64 (@HeckeWeil.Money.payLeft 16384000 _ _ q66 q64 (@HeckeWeil.Money.payLeaf 0 16384000 q64)))
      have q397 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q396)
      have q398 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payRight 16384000 q145 _ q382 q57 (@HeckeWeil.Money.payLeft 16384000 q58 _ q144 q57
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555760640000 16384000 q57)))
      have q399 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q398)
      have q405 := fun (q400 : 0 < q67) (q401 : 0 ≤ q53) => have q404 := (fun (q402 : q65 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q401 q402) q400 :); (HeckeWeil.Money.refuteLe _ _ q404 :)
      have q409 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeaf 8192000 8192000 q51)
      let q410 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555777024000 q57 + q144
      have q411 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q409)
      have q412 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q411)
      let q413 := q56 + q410 + q75 + q372
      have q414 := HeckeWeil.Money.payScale 4096000 2 (q309 + q413) (q309 + (q382 + q410 + q75 + q372)) q51 q412
      have q415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q43)
      have q416 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q415)
      have q417 := HeckeWeil.Money.payRight _ _ _ q293 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q416)
      have q418 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q17) (HeckeWeil.Money.DB.evenNN (P u) 2000000)
      have q419 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q9)
      have q420 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q32)
      have q421 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q32) q420
      have q422 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 2 0 q33) q421
      have q423 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.mulNN _ _ q418 q419) q422
      have q424 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u)))
      have q425 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q26)
      have q426 := HeckeWeil.Money.DB.mulNN _ _ q423 (HeckeWeil.Money.DB.mulNN _ _ q424 q425)
      have q427 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 17 0 q36) q426
      have q428 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q427)
      have q429 := HeckeWeil.Money.payLe _ _ _ _ _ _ q414 (HeckeWeil.Money.payLeft _ _ _ q413 _ q417) q428
      have q430 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payRight 8192000 _ q410 q56 q57 (@HeckeWeil.Money.payLeft 8192000 _ _ q144 q57
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555768832000 8192000 q57)))
      let q431 := q308 + (q41 + (HeckeWeil.Money.scale 8192000 q43 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))))
      let q432 := q293 + (q289 + q431)
      have q433 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q430)
      let q434 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555768832000 q57
      have q435 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payLeaf 0 16384000 q60)
      have q436 := HeckeWeil.Money.payLeft _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q435)
      have q437 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q436)
      let q438 := q56 + (q434 + q61) + q75
      let q439 := q438 + q372
      have q440 := HeckeWeil.Money.payScale 8192000 2 (q432 + (q56 + (q434 + q144) + q75 + q372)) (q432 + q439) q60 q437
      have q446 := fun (q441 : 0 < q65) (q442 : 0 ≤ q63) => have q445 := (fun (q443 : q10 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q442 q443) q441 :); (HeckeWeil.Money.refuteLe _ _ q445 :)
      have q447 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q59) (Real.sqrt_nonneg q10)
      have q450 := HeckeWeil.Money.payLeft _ _ _ q431 _ (@HeckeWeil.Money.payRight 4096000 _ _ q133 q24 (@HeckeWeil.Money.payLeft 4096000 _ q25 q288 q24 (@HeckeWeil.Money.payLeaf 0 4096000 q24)))
      have q451 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q293 _ q450)
      have q452 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payLeaf 0 4096000 q21)
      let q453 := HeckeWeil.Money.scale 0 q24
      let q454 := q453 + q288
      have q455 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payLeft _ _ _ q454 _ q452)
      have q456 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q293 _ q455)
      have q457 := HeckeWeil.Money.payLeft _ _ _ q254 _ (@HeckeWeil.Money.payLeft 4096000 q165 _ q292 q10 (@HeckeWeil.Money.payRight 4096000 q150 _ _ q10 (@HeckeWeil.Money.payLeaf 0 4096000 q10)))
      let q458 := q22 + q454
      have q459 := HeckeWeil.Money.payLeft _ _ _ (q458 + q431) _ q457
      have q460 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q456 (HeckeWeil.Money.payLeft _ _ _ q439 _ q459)
      have q461 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast (R u))) (HeckeWeil.Money.NormLemma.rr q9)
      have q462 := HeckeWeil.Money.Translate.yes _ _ q461 (And.left (@And.right _ _ (@R_bounds u)))
      have q463 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.stepTL _ _ _ q298 q462)
      have q464 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _
        (HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q9 99))
      have q465 := HeckeWeil.Money.Translate.r_le _ _ _ _ q464 (HeckeWeil.Money.NormLemma.rr (P u))
      have q466 := HeckeWeil.Money.Translate.yes _ _ q465 (@And.left _ _ (@P_bounds u))
      have q467 := HeckeWeil.Money.DB.evenPos _ 4000000 (HeckeWeil.Money.stepTL _ _ _ q463 q466)
      have q468 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q17) q467
      have q469 := HeckeWeil.Money.DB.mulPP _ _ q468 (HeckeWeil.Money.stepTL _ _ _ q298 q462)
      have q470 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q469)
      have q471 := HeckeWeil.Money.payRight _ _ _ q308 _ (@HeckeWeil.Money.payRight 4096000 _ q45 q41 _ (@HeckeWeil.Money.payRight 4096000 _ _ q44 _ (@HeckeWeil.Money.payLeaf 0 4096000 _)))
      let q472 := HeckeWeil.Money.scale 4096000 q10
      let q473 := HeckeWeil.Money.scale 1391098165418333619568887945881524223915828169863438335716106239999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1 + q472 + q292 + q254
      have q474 := HeckeWeil.Money.payRight _ _ _ q473 _ (HeckeWeil.Money.payRight _ _ _ q458 _ q471)
      have q475 := HeckeWeil.Money.payRight 4096000 q38 (HeckeWeil.Money.scale 8192000 q37) (HeckeWeil.Money.scale 8192000 q31) q37 (HeckeWeil.Money.payLeaf 4096000 4096000 q37)
      have q476 := HeckeWeil.Money.payRight _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q475)
      have q477 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q473 _ q476)
      have q478 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q439 _ q474) q477
      have q483 := fun (q479 : 0 < q50) => have q482 := (fun (q480 : q42 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q480) q479 :); (HeckeWeil.Money.refuteLe _ _ q482 :)
      have q488 := fun (q484 : 0 < q53) => have q487 := (fun (q485 : q50 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q485) q484 :); (HeckeWeil.Money.refuteLe _ _ q487 :)
      have q494 := fun (q489 : 0 < q67) (q490 : 0 ≤ q65) => have q493 := (fun (q491 : q53 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q491 q490) q489 :); (HeckeWeil.Money.refuteLe _ _ q493 :)
      have q502 := HeckeWeil.Money.payRight _ _ _ q458 _ (@HeckeWeil.Money.payRight 4096000 q46 _ q308 q40 (@HeckeWeil.Money.payLeft 4096000 q41 _ q45 q40 (@HeckeWeil.Money.payLeaf 4096000 4096000 q40)))
      have q503 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q473 _ q502)
      have q504 := HeckeWeil.Money.payRight _ _ _ q22 _ (@HeckeWeil.Money.payRight 4096000 q288 q244 q453 _ (@HeckeWeil.Money.payRight 4096000 _ q28 _ _ (@HeckeWeil.Money.payLeaf 0 4096000 _)))
      let q505 := HeckeWeil.Money.scale 8192000 q40 + q45
      let q506 := q308 + q505
      have q507 := HeckeWeil.Money.payRight _ _ _ q473 _ (HeckeWeil.Money.payLeft _ _ _ q506 _ q504)
      have q508 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q503 (HeckeWeil.Money.payLeft _ _ _ q439 _ q507)
      have q509 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addPN _ _ q469 q422) (HeckeWeil.Money.DB.mulPP _ _ q298 q301)
      have q510 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q509)
      have q511 := HeckeWeil.Money.payLeaf 0 200706703999182458457493571761870469472778555744256000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      have q512 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q511)
      have q513 := HeckeWeil.Money.payRight _ _ _ q438 _ (HeckeWeil.Money.payLeft _ _ _ q274 _ q512)
      let q514 := q22 + (q453 + q244) + q506
      let q515 := q473 + q514
      have q516 := HeckeWeil.Money.payRight _ _ _ q371 _ (@HeckeWeil.Money.payRight 200706703999182458457493571761870469472778555744256000 q161 _ q84 q85
        (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555744256000 q86 _ q160 q85
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555744256000 q85)))
      have q517 := HeckeWeil.Money.payRight _ _ _ q438 _ (HeckeWeil.Money.payLeft _ _ _ q274 _ q516)
      have q518 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q515 _ q513) (HeckeWeil.Money.payRight _ _ _ q515 _ q517)
      let q519 := q370 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      have q520 := HeckeWeil.Money.payRight _ _ _ q519 _ (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555744256000 q84 _ q161 q83
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555744256000 q83))
      have q521 := HeckeWeil.Money.payRight _ _ _ q438 _ (HeckeWeil.Money.payLeft _ _ _ q274 _ q520)
      let q523 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q81)
      let q525 := (HeckeWeil.Money.NormLemma.qp 99 0 * q10) ^ HeckeWeil.Money.NormLemma.qp 8 9
      have q530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q82) _ (HeckeWeil.Money.payLeaf 0 1 q523)
      let q531 := HeckeWeil.Money.scale 1 q12
      let q532 := HeckeWeil.Money.scale 1 q10
      let q533 := HeckeWeil.Money.scale 1 q525
      let q534 := q532 + q533
      have q535 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q530)
      let q536 := HeckeWeil.Money.scale 0 q523
      have q537 := HeckeWeil.Money.payLeft _ _ _ q536 _ (HeckeWeil.Money.payLeaf 1 1 q82)
      have q538 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q537)
      have q540 := HeckeWeil.Money.payRight _ _ _ q532 _ (HeckeWeil.Money.payLeaf 0 1 q525)
      let q541 := HeckeWeil.Money.scale 2 q82 + q536
      let q542 := q531 + q541
      have q543 := HeckeWeil.Money.payLeft _ _ _ q541 _ (HeckeWeil.Money.payLeaf 1 1 q12)
      let q544 := HeckeWeil.Money.scale 0 q525
      have q545 := HeckeWeil.Money.payRight 1 q542 (HeckeWeil.Money.scale 2 q12 + q541) (q532 + q544) q12 q543
      have q554 := fun (q522 : q523 = q82) (q524 : q525 ≤ q12) (q526 : q12 ≤ q10) (q527 : 0 < q525) (q528 : q10 ≤ q523) => have q539 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q538 (HeckeWeil.Money.weakenEq _ _ q522) :);
        have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q542 _ q540) q545 q524 :); have q547 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 (@HeckeWeil.Money.payLeft 1 _ _ q542 q10
        (@HeckeWeil.Money.payLeft 1 q532 _ q544 q10 (@HeckeWeil.Money.payLeaf 1 1 q10))) q526 :); have q548 := (HeckeWeil.Money.stepLL _ _ _ q539 (HeckeWeil.Money.stepLL _ _ _ q546 q547) :); have q549 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payLeft 1 q534 _ _ q10 (@HeckeWeil.Money.payLeft 1 q532 _ q533 q10 (@HeckeWeil.Money.payLeaf 1 1 q10))) q535 q528 :); have q553 := (fun (q529 : q82 ≤ 0) => have q550 := (HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 1 _ _ _ q82 _ (@HeckeWeil.Money.payRight 1 _ q542 _ q82 (HeckeWeil.Money.payRight _ _ _ q531 _ q537)) (@HeckeWeil.Money.payZero 1 _) q529) q549 :); have q551 := (HeckeWeil.Money.stepTL _ _ _
        (@HeckeWeil.Money.payLt 0 _ _ _ _ q525 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ q542 q525 (@HeckeWeil.Money.payRight 1 q544 q533 _ q525 (HeckeWeil.Money.payLeaf 0 1 q525))) q527) q550 :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q548 q551) :) :); (HeckeWeil.Money.refuteLe _ _ q553 :)
      have q555 := HeckeWeil.Money.NormLemma.ticomm q81 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q556 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q557 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q558 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) (10 ^ 1)
      have q559 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
      have q560 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
      have q561 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
      have q562 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q560 q561
      have q563 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q559 q562)
      have q564 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q563) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
      have q565 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q564
      have q566 := HeckeWeil.Money.NormLemma.tr _ _ _ q565 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
      have q567 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q558 q566)
      have q568 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q10 _)) q567
      have q569 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 9 true 1)) _ _ _ q568 (HeckeWeil.Money.NormLemma.rr q12)
      have q570 := HeckeWeil.Money.Translate.yes _ _ q569 (@And.left _ _ (@R_bounds u))
      have q571 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q81 q81
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q81)))
      have q572 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) q571
      have q573 := HeckeWeil.Money.Translate.yes _ _ q572 (Param.r_eq u.base)
      have q574 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q298 q462) (HeckeWeil.Money.weakenEq _ _ q573)
      have q579 := HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555752448000 1391098165418333619568887945881524223915828169863438335716106239999999999999999999999999999999999999999999876995205138847770023584134938907159853535508895878357903636 1
      have q580 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q472 _ q579)
      have q581 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q580)
      let q582 := HeckeWeil.Money.scale 401413407998364916914987143523740938945557111488512000 q83
      let q583 := q519 + (q582 + q161)
      let q584 := q438 + (q583 + q274)
      let q585 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555752448000 1 + q472 + q292
      let q586 := q585 + q254 + q514 + q584
      have q587 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744255999959039999999999999999999999999999999999999999999999982252951253621089312304737402814479851902396320282550556 6931 q586 (q515 + q584) 1
        (HeckeWeil.Money.payLeft _ _ _ q584 _ q581)
      have q588 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517861130000 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825505560000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q589 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q588
      have q590 := HeckeWeil.Money.payRight _ _ _ q585 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q589)
      have q591 := HeckeWeil.Money.payLeft _ _ _ q584 _ (HeckeWeil.Money.payLeft _ _ _ q514 _ q590)
      let q592 := q585 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4014134079983649169149871435237409389455571114885119999180799999999999999999999999999999999999999999999999645084916237237680783235764727046878328609914839343366690000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q253) + q514 + q584
      have q593 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744255999959039999999999999999999999999999999999999999999999982252951253621089312304737402814479851902396320282550556 10000 q586 q592 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q591
      have q594 := HeckeWeil.Money.payLt _ _ _ _ _ _ q587 q593 HeckeWeil.Money.LogConst.lower
      have q595 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825607960000 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q596 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q595
      have q597 := HeckeWeil.Money.payRight _ _ _ q585 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q596)
      have q598 := HeckeWeil.Money.payLeft _ _ _ q584 _ (HeckeWeil.Money.payLeft _ _ _ q514 _ q597)
      let q599 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825607960000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q253
      let q600 := q585 + q599 + q514 + q584
      have q601 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744255999959039999999999999999999999999999999999999999999999982255540370102678766018839069890207980958595163651775873 10000 q600 q592 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q598
      have q602 := HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555752448000 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1
      have q603 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q472 _ q602)
      have q604 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payLeft _ _ _ q599 _ q603)
      let q605 := HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995606552255768388501049926050683594474454452989862799636 1 + q472
      let q606 := q605 + q292
      let q607 := q606 + q599
      let q608 := q607 + q514 + q584
      have q609 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744255999959039999999999999999999999999999999999999999999999982255540370102678766018839069890207980958595163651775873 6932 q600 q608 1
        (HeckeWeil.Money.payLeft _ _ _ q584 _ q604)
      have q610 := HeckeWeil.Money.payLt _ _ _ _ _ _ q601 q609 HeckeWeil.Money.LogConst.upper
      have q611 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
      have q612 := HeckeWeil.Money.payRight _ _ _ q453 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q611)
      have q613 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q612)
      have q614 := HeckeWeil.Money.payLeft _ _ _ q584 _ (HeckeWeil.Money.payRight _ _ _ q607 _ q613)
      let q615 := q22 + (q453 + q29)
      let q616 := q615 + q506
      let q617 := q607 + q616 + q584
      have q618 := HeckeWeil.Money.payScale 2000 4096 q617 q608 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q614
      have q619 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825607960000 12986000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))
      have q620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q619
      have q621 := HeckeWeil.Money.payRight _ _ _ q606 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q620)
      have q622 := HeckeWeil.Money.payLeft _ _ _ q584 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q621)
      let q623 := q606 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825620946000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q253) + q616
      let q624 := q623 + q584
      have q625 := HeckeWeil.Money.payScale 2000 6493 q617 q624 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q622
      have q626 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
      have q627 := HeckeWeil.Money.stepTL _ _ _ q610 (HeckeWeil.Money.payLe _ _ _ _ _ _ q618 q625 q626)
      have q629 := HeckeWeil.Money.payRight _ _ _ q623 _ (@HeckeWeil.Money.payRight 16384000 _ _ q438 _ (@HeckeWeil.Money.payRight 16384000 _ q274 q583 _ (@HeckeWeil.Money.payRight 16384000 _ _ q273 _ q196)))
      let q630 := q273 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8 0))))
      let q631 := q438 + (q583 + q630)
      let q632 := q623 + q631
      have q633 := HeckeWeil.Money.payScale 4000 4096 q632 q624 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q629
      have q634 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825620946000 76088000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))
      have q635 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q634
      have q636 := HeckeWeil.Money.payRight _ _ _ q606 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q635)
      have q637 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q636)
      let q638 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825697034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q253
      have q639 := HeckeWeil.Money.payScale 4000 19022 q632 (q606 + q638 + q616 + q631) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q637
      have q640 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have q641 := HeckeWeil.Money.payLeft _ _ _ q116 _ (HeckeWeil.Money.payLeaf 4096000 4096000 q12)
      have q642 := HeckeWeil.Money.payLeft 4096000 (q605 + q117) q606 q638 q12 (HeckeWeil.Money.payRight _ _ _ q605 _ q641)
      have q643 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q642)
      have q644 := HeckeWeil.Money.payRight _ _ _
        (HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995606552255768388501049926050683594474454452989862799636 1) _
        (HeckeWeil.Money.payLeaf 4096000 4096000 q10)
      have q645 := HeckeWeil.Money.payLeft _ _ _ q638 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q644)
      have q646 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q645)
      have q647 := HeckeWeil.Money.payLe _ _ _ _ _ _ q643 q646 (HeckeWeil.Money.DB.logPosLe _ _ q298 q462)
      have q648 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q633 q639 q640) q647
      have q649 := HeckeWeil.Money.payRight _ _ _ q582 _ (@HeckeWeil.Money.payRight 5898240000000 _ q160 q86 q87 (@HeckeWeil.Money.payLeaf 5898240000000 5898240000000 q87))
      have q650 := HeckeWeil.Money.payLeft _ _ _ q630 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q649)
      let q651 := HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995606552255768388501049926050683594474454452989862799636 1 + HeckeWeil.Money.scale 8192000 q10
      have q652 := HeckeWeil.Money.payRight _ _ _ (q651 + q117 + q638 + q616) _ (HeckeWeil.Money.payRight _ _ _ q438 _ q650)
      have q653 := HeckeWeil.Money.payLeaf 10485760000000 5898240000000 q14
      have q654 := HeckeWeil.Money.payRight _ _ _ q651 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q653)
      have q655 := HeckeWeil.Money.payLeft _ _ _ q616 _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q654)
      let q656 := q582 + q88
      let q657 := q438 + (q519 + q656 + q630)
      have q658 := HeckeWeil.Money.payLe _ _ _ _ _ _ q652 (HeckeWeil.Money.payLeft _ _ _ q657 _ q655) (HeckeWeil.Money.DB.logPosLe _ _ q463 q466)
      have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 401413407998364916914987143523740938945557111488512000 (Real.log 1)) _ q106
      have q660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825697034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q659
      let q661 := q651 + q15
      have q662 := HeckeWeil.Money.payLeft _ _ _ q616 _ (HeckeWeil.Money.payRight _ _ _ q661 _ q660)
      have q663 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 32768000 q78)
      have q664 := HeckeWeil.Money.payLeft _ _ _ q630 _ (HeckeWeil.Money.payLeft _ _ _ q656 _ q663)
      let q665 := q105 + q5
      let q666 := HeckeWeil.Money.scale 401413407998364916914987143523740938945557111488512000 (Real.log 1) + q665
      let q667 := q661 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825697034000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q666) + q616
      have q668 := HeckeWeil.Money.payRight _ _ _ q667 _ (HeckeWeil.Money.payRight _ _ _ q438 _ q664)
      have q669 := HeckeWeil.Money.DB.evenPos _ 320000 (HeckeWeil.Money.stepTL _ _ _ q463 q466)
      have q670 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q2) q669
      have q672 := HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555744256000 q83
      let q673 := q79 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      have q674 := HeckeWeil.Money.payRight _ _ _ q673 _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q672)
      have q675 := HeckeWeil.Money.payRight _ _ _ q438 _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q674)
      have q676 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payRight 200706703999182458457493571761870469472778555744256000 _ _ q56 q57
        (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555744256000 q434 _ q61 q57
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555768832000 200706703999182458457493571761870469472778555744256000 q57)))
      let q677 := q673 + q89
      have q678 := HeckeWeil.Money.payLeft _ _ _ (q677 + q630) _ q676
      have q682 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q523) _ (HeckeWeil.Money.payLeaf 0 1 q82)
      have q683 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q82) _ (HeckeWeil.Money.payLeaf 1 1 q523)
      have q688 := fun (q679 : q523 = q82) (q680 : q523 ≤ q10) => have q684 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q532 _ q682) (HeckeWeil.Money.payRight _ _ _ q532 _ q683)
        (HeckeWeil.Money.flipEq _ _ q679) :); have q687 := (fun (q681 : q10 < q82) => have q685 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q523 q10 (HeckeWeil.Money.payRight _ _ _ q532 _ q683)
        (@HeckeWeil.Money.payLeft 1 q532 _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q680) (@HeckeWeil.Money.payLt 0 _ _ _ q10 q82 (@HeckeWeil.Money.payLeft 1 q532 _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10))
        (HeckeWeil.Money.payRight _ _ _ q532 _ q682) q681) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q684 q685) :) :); (HeckeWeil.Money.refuteLt _ _ q687 :)
      have q689 := HeckeWeil.Money.DB.rpPos _ q81 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q690 := HeckeWeil.Money.DB.logPosLe _ _ q689 (HeckeWeil.Money.flipEq _ _ q573)
      have q691 := HeckeWeil.Money.protectCut _ q688 (HeckeWeil.Money.DB.rpLog _ _ _ q555 q556) q690
      let q695 := q56 + (HeckeWeil.Money.scale 401413407998364916914987143523740938945557111513088000 q57 + q61) + q75
      have q696 := HeckeWeil.Money.payRight _ _ _ q695 _ (@HeckeWeil.Money.payRight 20070670399918245845749357176187046947277855574425599995904000 _ q630 q677 _
        (@HeckeWeil.Money.payLeft 20070670399918245845749357176187046947277855574425599995904000 _ q273 _ _ (@HeckeWeil.Money.payLeft 20070670399918245845749357176187046947277855574425599995904000 _ _ q272 _ q176)))
      have q697 := HeckeWeil.Money.payLeaf 0 20070670399918245845749357176187046947277855574425599995904000 q92
      have q698 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q697
      have q699 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000
        (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)))) _ q698
      have q700 := HeckeWeil.Money.payRight _ _ _ q695 _ (HeckeWeil.Money.payRight _ _ _ q677 _ q699)
      let q702 : ℝ := Nat.cast u.Y
      have q705 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1 q91) _ (HeckeWeil.Money.payLeaf 0 1 q702)
      have q706 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
        (HeckeWeil.Money.payLeaf 1 1 q91)
      have q707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q702) _ q706
      have q712 := fun (q701 : q702 ≤ q91) (q703 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q702) =>
        have q709 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q705 q703 :); have q711 := (fun (q704 : q91 < Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q708 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q707 (@HeckeWeil.Money.payRight 1 _ _ _ _
        (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q704 :); have q710 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q705 q707 q701) (HeckeWeil.Money.stepTL _ _ _ q708 q709) :);
        (HeckeWeil.Money.crash _ q710 :) :); (HeckeWeil.Money.refuteLt _ _ q711 :)
      have q713 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
      have q714 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
      have q715 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
      have q716 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
      have q717 := HeckeWeil.Money.NormLemma.tr _ _ _ q714 (HeckeWeil.Money.NormLemma.tr _ _ _ q715 q716)
      have q718 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q717
      have q719 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q718) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
      have q720 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q719
      have q721 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
      have q722 := HeckeWeil.Money.NormLemma.tr _ _ _ q713 (HeckeWeil.Money.NormLemma.tr _ _ _ q720 q721)
      have q723 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q722
      have q724 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q81) q723
      have q725 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q702) q724
      have q726 := HeckeWeil.Money.Translate.yes _ _ q725 (y_small u)
      have q727 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q728 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q727
      have q729 := HeckeWeil.Money.NormLemma.tr _ _ _ q728 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q730 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q729
      have q731 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q730) (HeckeWeil.Money.NormLemma.rr q702)
      have q732 := HeckeWeil.Money.protectCut _ q712 q726 (HeckeWeil.Money.Translate.yes _ _ q731 (y_big u))
      have q733 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q91) (@Real.exp_pos _) q732
      have q734 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q667 _ q696) (HeckeWeil.Money.payRight _ _ _ q667 _ q700) q733
      have q735 := HeckeWeil.Money.payLeft _ _ _ q75 _ (@HeckeWeil.Money.payRight 200706703999182458457493571761870469472778555752448000 _ _ q56 q57
        (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555752448000 q58 _ q61 q57
        (@HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555760640000 200706703999182458457493571761870469472778555752448000 q57)))
      let q736 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000 q92 + (HeckeWeil.Money.scale 16384000
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))))
      let q737 := q677 + q736
      let q738 := HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555202994322788477729933205330317939116478857962010378000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q666
      let q739 := HeckeWeil.Money.scale 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 1 + HeckeWeil.Money.scale 8192000 q10 + q15 + q738 + q616
      have q740 := HeckeWeil.Money.payRight _ _ _ q739 _ (HeckeWeil.Money.payLeft _ _ _ q737 _ q735)
      have q741 := HeckeWeil.Money.payLeft _ _ _ q738 _ (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555752448000 _ q651 q15 _ (@HeckeWeil.Money.payLeft 200706703999182458457493571761870469472778555752448000 _ _ _ _
        (@HeckeWeil.Money.payLeaf 1391298872122332802027345439453286094385300948419182591716065279999999999999999999999999999999999999999999876995405845551769206042592432478921724004981674434110351636 200706703999182458457493571761870469472778555752448000 _)))
      let q742 := q695 + q737
      have q743 := HeckeWeil.Money.payLeft _ _ _ q742 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q741)
      have q744 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822529512536210893123047374028144798519023963202825697034000 25690458111895354682559177185519420092515655136313344000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q744
      have q746 := HeckeWeil.Money.payRight _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q666 _ q745)
      have q747 := HeckeWeil.Money.payLeft _ _ _ q742 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q746)
      let q748 := q667 + q742
      have q749 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555752448000 128 q748 (q661 + q738 + q616 + q742) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q747
      have q750 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q740 q743) (HeckeWeil.Money.payNeg _ _ _ _ q749)
      let q751 := q76 + q737
      let q752 := q57 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q753 := HeckeWeil.Money.payScale 589823991808000 340282366920938463463374607431768211456 (q739 + q751) q748 q752 q750
      have q754 := HeckeWeil.Money.payLeft _ _ _ q738 _ (@HeckeWeil.Money.payLeft 589823991808000 _ q11 q15 q10 (@HeckeWeil.Money.payRight 589823991808000 _ _ _ q10 (@HeckeWeil.Money.payLeaf 8192000 589823991808000 q10)))
      have q755 := HeckeWeil.Money.payLeft _ _ _ q751 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q754)
      have q757 := HeckeWeil.Money.payLeaf 200706703999182458457493571761870469472778555744256000 200706703999182458457493571761870469472778555744256000 (Real.log 1)
      have q758 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555202994322788477729933205330317939116478857962010378000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q665 _ q757)
      have q759 := HeckeWeil.Money.payLeft _ _ _ q616 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q758)
      have q760 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555202994322788477729933205330317939116478857962010378000 200706703999182458457493571761870469472778555744256000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q761 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q760
      let q762 := HeckeWeil.Money.scale 200706703999182458457493571761870469472778555744256000 (Real.log 1) + q665
      have q763 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payLeft _ _ _ q762 _ q761)
      have q764 := HeckeWeil.Money.payLeft _ _ _ q751 _ (HeckeWeil.Money.payLeft _ _ _ q616 _ q763)
      let q765 := q16 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517754634000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q762)
      let q766 := q765 + q616
      have q767 := HeckeWeil.Money.payScale 200706703999182458457493571761870469472778555744256000 1 (q16 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555202994322788477729933205330317939116478857962010378000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q762) + q616 + q751) (q766 + q751) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q764
      have q768 := HeckeWeil.Money.payLeft _ _ _ q89 _ (@HeckeWeil.Money.payRight 200706703999182458457493571761870469472778555744256000 _ _ q79 _ q511)
      have q769 := HeckeWeil.Money.payRight _ _ _ q76 _ (HeckeWeil.Money.payLeft _ _ _ q736 _ q768)
      have q770 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q767 (HeckeWeil.Money.payRight _ _ _ q766 _ q769)
      have q771 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q776 := HeckeWeil.Money.scale 3862 q40
      let q777 := HeckeWeil.Money.scale 3862 q24 + q776
      let q778 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q777
      have q779 := HeckeWeil.Money.payScale 1 6931 q778 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 13862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q777) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _
        (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
      have q780 := HeckeWeil.Money.payScale 1 10000 q778 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q777) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (@HeckeWeil.Money.payLeft 10000 _ _ q777 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 10000 _)))
      have q781 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 3862 q453 _ q776 q24
        (@HeckeWeil.Money.payLeaf 0 3862 q24))
      have q782 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 3862 q776 _ q453 q40
        (@HeckeWeil.Money.payLeaf 3862 3862 q40))
      let q784 := q453 + q776
      have q785 := HeckeWeil.Money.payScale 3862 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 23862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q784) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q784) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 3862 _ _ _ _ (@HeckeWeil.Money.payRight 3862 _ _ _ _ (@HeckeWeil.Money.payLeaf 23862 3862 _)))
      have q786 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q785 (@HeckeWeil.Money.payRight 3862 q784 q777 _ q24 (@HeckeWeil.Money.payLeft 3862 q453 _ q776 q24 (@HeckeWeil.Money.payLeaf 0 3862 q24)))
      have q787 := HeckeWeil.Money.payScale 6931 2 q778 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q777) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (@HeckeWeil.Money.payLeft 13862 _ _ q777 _ (@HeckeWeil.Money.payRight 13862 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 13862 _)))
      have q792 := fun (q772 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q773 : q24 < q40) (q774 : q40 < HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q24) => have q783 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q779 q780 q772) (HeckeWeil.Money.payLt _ _ _ _ _ _ q781 q782 q773) :); have q791 := (fun
        (q775 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q788 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q787 (@HeckeWeil.Money.payLeft 6931 _ _ q777 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 6931 _))) q775 :); have q789 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q782 q786 q774) q788 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q783 q789) :) :);
        (HeckeWeil.Money.refuteLe _ _ q791 :)
      let q794 := HeckeWeil.Money.scale 1 q34
      let q795 := HeckeWeil.Money.scale 3 q33
      let q799 := HeckeWeil.Money.scale 1 q23
      let q800 := q799 + HeckeWeil.Money.scale 0 q33
      let q801 := HeckeWeil.Money.scale 1 q35
      let q802 := q794 + q801
      let q803 := q800 + q802
      let q804 := q799 + q795
      have q805 := HeckeWeil.Money.payScale 1 3 q803 (q804 + q802) q33 (@HeckeWeil.Money.payLeft 3 _ _ _ q33 (@HeckeWeil.Money.payRight 3 _ q795 _ q33 (@HeckeWeil.Money.payLeaf 0 3 q33)))
      let q806 := HeckeWeil.Money.scale 2 q34
      have q807 := HeckeWeil.Money.payScale 1 1 q803 (q800 + (q806 + q801)) q34 (@HeckeWeil.Money.payRight 1 q802 _ q800 q34 (@HeckeWeil.Money.payLeft 1 q794 _ q801 q34 (@HeckeWeil.Money.payLeaf 1 1 q34)))
      have q809 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q800 q802 q23 (@HeckeWeil.Money.payLeft 1 _ q799 _ q23 (@HeckeWeil.Money.payLeaf 0 1 q23))) (@HeckeWeil.Money.payRight 1 q802 _ q800 q34
        (@HeckeWeil.Money.payLeft 1 q794 q806 q801 q34 (@HeckeWeil.Money.payLeaf 1 1 q34)))
      let q811 := HeckeWeil.Money.scale 0 q23
      let q812 := q811 + HeckeWeil.Money.scale 0 q33
      let q813 := q794 + HeckeWeil.Money.scale 2 q35
      have q814 := HeckeWeil.Money.payRight _ _ _ q811 _ (HeckeWeil.Money.payLeaf 0 3 q33)
      let q815 := q811 + q795
      have q816 := HeckeWeil.Money.payLeft 3 q812 q815 q813 q33 q814
      have q818 := HeckeWeil.Money.payRight _ _ _ q815 _ (@HeckeWeil.Money.payRight 1 q801 _ q794 q35 (@HeckeWeil.Money.payLeaf 1 1 q35))
      have q819 := HeckeWeil.Money.payLeft _ _ _ q795 _ (HeckeWeil.Money.payLeaf 0 1 q23)
      have q820 := HeckeWeil.Money.payLeft 1 q815 q804 q802 q23 q819
      have q824 := fun (q793 : q794 = q795) (q796 : q35 = q35) (q797 : 0 < q33) => have q808 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q805 q807 (HeckeWeil.Money.flipEq _ _ q793) :); have q810 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q809
        (@HeckeWeil.Money.payRight 1 q802 _ _ q35 (@HeckeWeil.Money.payRight 1 q801 _ q794 q35 (@HeckeWeil.Money.payLeaf 1 1 q35))) (HeckeWeil.Money.flipEq _ _ q796) :); have q817 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payZero 3 (q812 + q813)) q816 q797 :); have q823 := (fun (q798 : q35 ≤ q23) => have q821 := (HeckeWeil.Money.payLe 1 (q815 + q813) (q815 + q802) (q804 + q802) q35 q23 q818 q820 q798 :);
        have q822 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q808 q810) (HeckeWeil.Money.stepTL _ _ _ q817 q821) :); (HeckeWeil.Money.crash _ q822 :) :); (HeckeWeil.Money.refuteLe _ _ q823 :)
      have q825 := HeckeWeil.Money.DB.evenPos _ 200000000 (HeckeWeil.Money.stepTL _ _ _ q463 q466)
      have q826 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
      have q827 := HeckeWeil.Money.NormLemma.tr _ _ _ q826 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
      have q828 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q827
      have q829 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q32) q828
      have q830 := HeckeWeil.Money.Translate.yes _ _ q829 (D_real u)
      have q831 := HeckeWeil.Money.stepTL _ _ _ q825 (HeckeWeil.Money.flipEq _ _ q830)
      have q832 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q32) q831
      have q833 := HeckeWeil.Money.protectCut _ q824 (HeckeWeil.Money.DB.mulScale 2 0 q33) (HeckeWeil.Money.NormLemma.rr q35) q832
      have q834 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q23) _ _ _ (HeckeWeil.Money.Bridge.right q35) q469 q833
      let q838 := HeckeWeil.Money.scale 2 q23
      let q839 := HeckeWeil.Money.scale 0 q35
      have q840 := HeckeWeil.Money.payLeft _ _ _ (q806 + q839) _ (HeckeWeil.Money.payLeaf 2 2 q23)
      let q841 := HeckeWeil.Money.scale 4 q23
      have q842 := HeckeWeil.Money.payRight _ _ _ q841 _ (@HeckeWeil.Money.payLeft 2 q806 _ q839 q34 (@HeckeWeil.Money.payLeaf 2 2 q34))
      have q848 := fun (q835 : q35 = q35) (q836 : q806 < q35) => have q843 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q838 q35 (@HeckeWeil.Money.payRight 2 _ _ q806 q35 (@HeckeWeil.Money.payLeaf 0 2 q35)))
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q840 q842) (HeckeWeil.Money.weakenEq _ _ q835) :); have q844 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q34 q842) (@HeckeWeil.Money.payRight 1 _ _ q841 q35
        (@HeckeWeil.Money.payRight 1 q839 q801 q806 q35 (@HeckeWeil.Money.payLeaf 0 1 q35))) q836 :); have q847 := (fun (q837 : q838 ≤ q35) => have q845 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q23
        (@HeckeWeil.Money.payLeft 2 q838 q841 _ q23 (HeckeWeil.Money.payLeaf 2 2 q23))) (@HeckeWeil.Money.payRight 1 _ _ q838 q35 (@HeckeWeil.Money.payRight 1 q801 _ q806 q35 (@HeckeWeil.Money.payLeaf 1 1 q35))) q837 :);
        have q846 := (HeckeWeil.Money.stepLT _ _ _ q843 (HeckeWeil.Money.stepTL _ _ _ q844 q845) :); (HeckeWeil.Money.crash _ q846 :) :); (HeckeWeil.Money.refuteLe _ _ q847 :)
      let q850 := Real.log q34
      let q851 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q850
      have q856 := fun (q849 : q851 < q40) (q852 : 0 < q35) => have q855 := (fun (q853 : q35 ≤ q806) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q35 q40 (HeckeWeil.Money.Bridge.right q35) _ q806 q851
        (@HeckeWeil.Money.Bridge.dyadic _ q34 q850 (@HeckeWeil.Money.Bridge.right q34) 1) q852 q853) q849 :); (HeckeWeil.Money.refuteLe _ _ q855 :)
      let q858 := Real.log q33
      let q859 := Real.log q32
      let q860 := Real.log (P u ^ 200000000)
      let q861 := q21 + q10
      let q862 := Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + q858
      have q889 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q18
      have q890 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 (Real.log 1)) _ q889
      have q891 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q890
      let q892 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q21
      let q893 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q24
      let q894 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q858
      let q895 := q893 + q894
      let q896 := q892 + q895
      let q897 := HeckeWeil.Money.scale 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q525
      let q898 := HeckeWeil.Money.scale 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471163944960 q10 + q897
      let q899 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 1 + q898
      let q900 := HeckeWeil.Money.scale 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q12
      let q901 := q900 + (HeckeWeil.Money.scale 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999999999999937895212215242030878715716575458394251032788992000000000 q14 + HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      let q902 := q899 + q901
      have q903 := HeckeWeil.Money.payRight _ _ _ q902 _ (HeckeWeil.Money.payLeft _ _ _ q896 _ q891)
      let q904 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q859
      let q905 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q850 + HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960
        (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
      let q906 := q904 + q905
      let q907 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q40
      let q908 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 q57
      let q909 := q907 + (q908 + HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
      let q910 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 q83
      let q911 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 q85
      let q912 := q911 + HeckeWeil.Money.scale 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q87
      let q913 := q910 + q912
      let q914 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q860
      let q915 := HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000 q92
      let q916 := HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q915
      let q917 := q914 + q916
      let q918 := q913 + q917
      let q919 := q906 + q909 + q918
      have q920 := HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999999999999937895212215242030878715716575458394251032788992000000000 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885020655779840000000 q14
      have q921 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q920
      have q922 := HeckeWeil.Money.payRight _ _ _ q899 _ (HeckeWeil.Money.payRight _ _ _ q900 _ q921)
      let q923 := HeckeWeil.Money.scale 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 (Real.log 1) + HeckeWeil.Money.scale 0 q18) + q896
      have q924 := HeckeWeil.Money.payLeft _ _ _ q919 _ (HeckeWeil.Money.payLeft _ _ _ q923 _ q922)
      let q925 := q900 + (HeckeWeil.Money.scale 710836253203163612636451019940666523003125759999999999999999999999999999999999999999999999999999999999999936653116459546871496290030906967562136053444771840000000 q14 + HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      let q926 := q899 + q925
      have q927 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 4000000 (q902 + q923 + q919)
        (q926 + q923 + q919) q14 q924
      have q929 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q21
      let q930 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q18
      let q931 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 (Real.log 1) + q930
      let q932 := HeckeWeil.Money.scale 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q931
      have q933 := HeckeWeil.Money.payRight _ _ _ q932 _ (HeckeWeil.Money.payLeft _ _ _ q895 _ q929)
      have q934 := HeckeWeil.Money.payLeft _ _ _ q919 _ (HeckeWeil.Money.payRight _ _ _ q926 _ q933)
      have q936 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q858
      let q937 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999999999999378952122152420308787157165754583942510327889920 q21
      have q938 := HeckeWeil.Money.payRight _ _ _ q937 _ (HeckeWeil.Money.payRight _ _ _ q893 _ q936)
      have q939 := HeckeWeil.Money.payRight _ _ _ q926 _ (HeckeWeil.Money.payRight _ _ _ q932 _ q938)
      have q940 := HeckeWeil.Money.payLeft _ _ _ q918 _
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q906 q909 q859
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q904 q905 q859
        (@HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q859)))
      let q941 := HeckeWeil.Money.scale 0 q858
      let q942 := q937 + (q893 + q941)
      let q943 := q932 + q942
      let q944 := q926 + q943
      have q945 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q944 _ q940)
      have q948 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 1) _
        (@HeckeWeil.Money.payLeft 68296032170500033370953137209985607112065023999999999999999999999999999999999999999999999999999999999999993913730797093719026114140224394922636601213321216000000000 _ _ q897 q10
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 68296032170500033370953137209985607112065023999999999999999999999999999999999999999999999999999999999999993913730797093719026114140224394922636601213321216000000000 q10))
      have q949 := HeckeWeil.Money.payLeft _ _ _ q943 _ (HeckeWeil.Money.payLeft _ _ _ q925 _ q948)
      let q950 := HeckeWeil.Money.scale 0 q859
      let q951 := q950 + q905 + q909
      let q952 := q951 + q918
      let q953 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q10 + q897
      let q954 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 1 + q953
      let q955 := q954 + q925 + q943
      have q956 := HeckeWeil.Money.payScale 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 100 (q955 + q952)
        (q944 + q952) q10 (HeckeWeil.Money.payLeft _ _ _ q952 _ q949)
      have q957 := HeckeWeil.Money.payLeft _ _ _ q917 _
        (@HeckeWeil.Money.payRight 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q912 _ q910 q87
        (@HeckeWeil.Money.payRight 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 _ _ q911 q87
        (@HeckeWeil.Money.payLeaf 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q87)))
      have q958 := HeckeWeil.Money.payRight _ _ _ q955 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q957)
      have q960 := HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885020655779840000000 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999999999999937895212215242030878715716575458394251032788992000000000 q14
      have q961 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q960
      have q962 := HeckeWeil.Money.payRight _ _ _ q954 _ (HeckeWeil.Money.payRight _ _ _ q900 _ q961)
      let q963 := HeckeWeil.Money.scale 1365920643410000667419062744199712142241300479999999999999999999999999999999999999999999999999999999999999878274615941874380522282804487898452732024266424320000000 q87
      let q964 := q911 + q963
      let q965 := q910 + q964
      let q966 := q951 + (q965 + q917)
      have q967 := HeckeWeil.Money.payLeft _ _ _ q966 _ (HeckeWeil.Money.payLeft _ _ _ q943 _ q962)
      let q968 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885020655779840000000 q14
      let q969 := q968 + HeckeWeil.Money.scale 624443222110364153620049655345862389338944307200000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      let q970 := q900 + q969
      let q971 := q954 + q970 + q943
      have q972 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 200000000 (q971 + q966)
        (q955 + q966) q14 q967
      have q973 := HeckeWeil.Money.payRight _ _ _ q951 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q917 _ q965 q860
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q914 _ q916 q860
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q860)))
      have q975 := HeckeWeil.Money.payLeft _ _ _ q943 _
        (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q954 q970 _
        (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q953 _
        (@HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
      let q976 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999999999999378952122152420308787157165754583942510327889920 q860
      let q977 := q951 + (q965 + (q976 + q916))
      let q978 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1 + q953
      let q979 := q978 + q970
      let q980 := q979 + q943
      let q981 := q980 + q977
      have q982 := HeckeWeil.Money.payScale 624443222110364153620049655345862389338944307200000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q981 (q971 + q977) 1
        (HeckeWeil.Money.payLeft _ _ _ q977 _ q975)
      have q983 := HeckeWeil.Money.payRight _ _ _ q978 _ (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 q969 _ q900 _
        (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 _ _ q968 _
        (@HeckeWeil.Money.payLeaf 624443222110364153620049655345862389338944307200000000 624443222110364153620049655345862389338944307200000000 _)))
      have q984 := HeckeWeil.Money.payLeft _ _ _ q977 _ (HeckeWeil.Money.payLeft _ _ _ q943 _ q983)
      have q985 := HeckeWeil.Money.payScale 624443222110364153620049655345862389338944307200000000 1 q981 (q978 + (q900 + (q968 + HeckeWeil.Money.scale 1248886444220728307240099310691724778677888614400000000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q943 + q977)
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q984
      have q988 := HeckeWeil.Money.payRight _ _ _ q965 _ (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 q916 _ q976 _
        (@HeckeWeil.Money.payLeft 624443222110364153620049655345862389338944307200000000 _ _ q915 _ (@HeckeWeil.Money.payLeaf 624443222110364153620049655345862389338944307200000000 624443222110364153620049655345862389338944307200000000 _)))
      have q989 := HeckeWeil.Money.payRight _ _ _ q980 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q988)
      have q991 := HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072 (Real.log 1)
      have q992 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q930 _ q991)
      have q993 := HeckeWeil.Money.payRight _ _ _ q979 _ (HeckeWeil.Money.payLeft _ _ _ q942 _ q992)
      let q994 := q951 + (q965 + (q976 + (HeckeWeil.Money.scale 1248886444220728307240099310691724778677888614400000000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q915)))
      have q996 := HeckeWeil.Money.payLeaf 0 624443222110364153620049655345862389338944307200000000 q92
      have q997 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1248886444220728307240099310691724778677888614400000000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q996
      have q998 := HeckeWeil.Money.payRight _ _ _ q965 _ (HeckeWeil.Money.payRight _ _ _ q976 _ q997)
      let q999 := HeckeWeil.Money.scale 12488864442207283072400993106917247786778886144 (Real.log 1) + q930
      let q1000 := HeckeWeil.Money.scale 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q999
      let q1001 := q1000 + q942
      let q1002 := q979 + q1001
      have q1003 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q998)
      let q1004 := HeckeWeil.Money.scale 1248886444220728307240099310691724778677888614400000000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q272
      let q1005 := q976 + q1004
      let q1006 := q965 + q1005
      let q1007 := q1002 + (q951 + q1006)
      have q1008 := HeckeWeil.Money.payScale 6244432221103641536200496553458623893389443072 100000000 q1007 (q1002 + q994) q92 q1003
      have q1009 := HeckeWeil.Money.payLeft _ _ _ q1005 _ (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 q964 _ q910 q85 (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 q911 _ q963 q85
        (@HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072 q85)))
      have q1010 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q1009)
      let q1011 := q910 + (HeckeWeil.Money.scale 12488864442207283072400993106917247786778886144 q85 + q963) + q1005
      let q1012 := q951 + q1011
      have q1013 := HeckeWeil.Money.payScale 6244432221103641536200496553458623893389443072 1 q1007 (q1002 + q1012) q85 q1010
      let q1016 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1 + (q150 + q897) + q970
      have q1017 := HeckeWeil.Money.payRight _ _ _ q1016 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q942 q1000 q21
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q892 q937 _ q21 q929))
      have q1018 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1) _
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q150 _ q897 q10
        (@HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q10))
      have q1019 := HeckeWeil.Money.payLeft _ _ _ q1001 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1018)
      have q1020 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1017) (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1019)
      have q1021 := HeckeWeil.Money.payRight _ _ _ q1000 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q892 q24
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q893 _ q941 q24
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q24)))
      have q1022 := HeckeWeil.Money.payLeft _ _ _ q1012 _ (HeckeWeil.Money.payRight _ _ _ q1016 _ q1021)
      have q1024 := HeckeWeil.Money.payLeft _ _ _ q909 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q905 q950 q850
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ _ q850
        (@HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q850)))
      let q1025 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999999999999378952122152420308787157165754583942510327889920 q24
      let q1026 := q1016 + (q1000 + (q892 + (q1025 + q941)))
      have q1027 := HeckeWeil.Money.payRight _ _ _ q1026 _ (HeckeWeil.Money.payLeft _ _ _ q1011 _ q1024)
      have q1028 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960
        (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
      let q1029 := HeckeWeil.Money.scale 0 q850
      have q1030 := HeckeWeil.Money.payRight _ _ _ q950 _ (HeckeWeil.Money.payRight _ _ _ q1029 _ q1028)
      have q1031 := HeckeWeil.Money.payLeft _ _ _ q1011 _ (HeckeWeil.Money.payLeft _ _ _ q909 _ q1030)
      have q1032 := HeckeWeil.Money.payRight _ _ _ q1016 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q1000 q858
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q892 q858
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q941 q894 q1025 q858 q936)))
      let q1033 := q950 + (q1029 + HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999999999999378952122152420308787157165754583942510327889920 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0)))
      have q1034 := HeckeWeil.Money.payLeft _ _ _ (q1033 + q909 + q1011) _ q1032
      have q1035 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1026 _ q1031) q1034
      have q1037 := HeckeWeil.Money.payLeaf 0 6244432221103641536200496553458623893389443072 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      have q1038 := HeckeWeil.Money.payRight _ _ _ q907 _ (HeckeWeil.Money.payRight _ _ _ q908 _ q1037)
      have q1039 := HeckeWeil.Money.payLeft _ _ _ q1006 _ (HeckeWeil.Money.payRight _ _ _ q1033 _ q1038)
      let q1040 := q892 + (q1025 + q894)
      let q1041 := q1000 + q1040
      let q1042 := q1016 + q1041
      have q1043 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1042 _ q1039) (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 _ _ q1042 q85
        (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 q1006 q1011 _ q85 q1009))
      let q1044 := q908 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      let q1045 := q907 + q1044
      let q1046 := q1033 + q1045
      have q1047 := HeckeWeil.Money.payRight _ _ _ q1046 _ (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 q965 _ q1005 q83 (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 q910 _ q964 q83
        (@HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072 q83)))
      have q1051 := HeckeWeil.Money.payLeaf 0 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q525
      have q1052 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1) _ (HeckeWeil.Money.payRight _ _ _ q150 _ q1051)
      have q1053 := HeckeWeil.Money.payLeft _ _ _ q1041 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1052)
      let q1054 := HeckeWeil.Money.scale 12488864442207283072400993106917247786778886144 q83
      let q1055 := q1054 + q964 + q1005
      let q1056 := q1046 + q1055
      let q1057 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1 + (q150 + q544)
      have q1058 := HeckeWeil.Money.payRight _ _ _ q1057 _
        (@HeckeWeil.Money.payLeft 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q900 _ q969 q12
        (@HeckeWeil.Money.payLeaf 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q12))
      have q1059 := HeckeWeil.Money.payLeft _ _ _ q1056 _ (HeckeWeil.Money.payLeft _ _ _ q1041 _ q1058)
      let q1061 := q1057 + (HeckeWeil.Money.scale 136592064347969049616447094151701126184332660970618879999999999999999999999999999999999999999999999999999987827461593566390174380700757577002438957010584942291188446 q12 + q969)
      let q1062 := q1061 + q1041
      let q1063 := q1029 + HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0))
      let q1064 := q950 + q1063 + q1045
      let q1065 := q1064 + q1055
      let q1066 := q1062 + q1065
      have q1067 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 4096 q1066 (q1062 + q1056) (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0)) (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q1056 _ _
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q1046 q1055 _
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q1033 q1045 _ q1030)))
      have q1068 := HeckeWeil.Money.payRight _ _ _ q1061 _
        (@HeckeWeil.Money.payLeft 5523633521044133608169228315136177492459519999999999999999999999999999999999999999999999999999999999999999507755875138630989374391049468324406581977415680 q1000 _ q1040 _
        (@HeckeWeil.Money.payLeft 5523633521044133608169228315136177492459519999999999999999999999999999999999999999999999999999999999999999507755875138630989374391049468324406581977415680 _ _ q999 _
        (@HeckeWeil.Money.payLeaf 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 5523633521044133608169228315136177492459519999999999999999999999999999999999999999999999999999999999999999507755875138630989374391049468324406581977415680 _)))
      let q1069 := HeckeWeil.Money.scale 14531758479358677082203412610373661470228479999999999999999999999999999999999999999999999999999999999999999516764000096945532848425233763561890559746375680 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q999
      let q1070 := q1069 + q1040
      have q1071 := HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 6493 q1066 (q1061 + q1070 + q1065) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1065 _ q1068)
      have q1073 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1) _
        (@HeckeWeil.Money.payLeft 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q150 _ q544 q10
        (@HeckeWeil.Money.payLeaf 0 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q10))
      have q1074 := HeckeWeil.Money.payLeft _ _ _ q1070 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1073)
      have q1077 := HeckeWeil.Money.payRight _ _ _ q1054 _
        (@HeckeWeil.Money.payRight 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 _ q963 q911 q87
        (@HeckeWeil.Money.payLeaf 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q87))
      have q1078 := HeckeWeil.Money.payRight _ _ _ q1064 _ (HeckeWeil.Money.payLeft _ _ _ q1005 _ q1077)
      let q1079 := HeckeWeil.Money.scale 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q10
      let q1080 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1 + (q1079 + q544)
      have q1081 := HeckeWeil.Money.payRight _ _ _ (q1080 + q970 + q1070) _ q1078
      have q1082 := HeckeWeil.Money.payRight _ _ _ q1080 _
        (@HeckeWeil.Money.payRight 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q969 _ q900 q14
        (@HeckeWeil.Money.payLeft 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q968 _ _ q14
        (@HeckeWeil.Money.payLeaf 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999999999998757904244304840617574314331509167885020655779840000000 682960321705000333709531372099856071120650239999999999999999999999999999999999999999999999999999999999999939137307970937190261141402243949226366012133212160000000 q14)))
      let q1083 := q1054 + q912
      have q1084 := HeckeWeil.Money.payLeft _ _ _ (q1064 + (q1083 + q1005)) _ (HeckeWeil.Money.payLeft _ _ _ q1070 _ q1082)
      have q1086 := HeckeWeil.Money.payRight _ _ _ q1064 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ q1005 q1083 q860
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q914 q976 q1004 q860
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q860)))
      let q1087 := q1080 + q901 + q1070
      let q1088 := q914 + q1004
      let q1089 := q1083 + q1088
      have q1090 := HeckeWeil.Money.payLeft _ _ _ q1089 _
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q1045 q859
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q950 q904 q1063 q859
        (@HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q859)))
      have q1092 := HeckeWeil.Money.payLeft _ _ _ q1070 _
        (@HeckeWeil.Money.payLeft 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q1080 _ q901 q525
        (@HeckeWeil.Money.payRight 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 _ _ _ q525
        (@HeckeWeil.Money.payRight 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 q544 q897 q1079 q525 q1051)))
      let q1093 := q904 + q1063
      let q1094 := q1093 + q1045
      let q1095 := q1094 + q1089
      have q1098 := HeckeWeil.Money.payRight _ _ _ q1069 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q895 _ q892 q24
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q893 q1025 q894 q24
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q24)))
      let q1099 := q1079 + q897
      let q1100 := HeckeWeil.Money.scale 6244432221103641536200496553458623893389443072 1 + q1099 + q901
      have q1101 := HeckeWeil.Money.payLeft _ _ _ q1095 _ (HeckeWeil.Money.payRight _ _ _ q1100 _ q1098)
      have q1102 := HeckeWeil.Money.payLeft _ _ _ q1089 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q1045 _ q1093 q40
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q907 _ q1044 q40
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q40)))
      let q1103 := q1100 + (q1069 + q896)
      have q1105 := HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072 q83
      have q1106 := HeckeWeil.Money.payLeft _ _ _ q1088 _ (HeckeWeil.Money.payLeft _ _ _ q912 _ q1105)
      let q1107 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999999999999378952122152420308787157165754583942510327889920 q40
      let q1108 := q1093 + (q1107 + q1044)
      have q1109 := HeckeWeil.Money.payRight _ _ _ q1103 _ (HeckeWeil.Money.payRight _ _ _ q1108 _ q1106)
      have q1110 := HeckeWeil.Money.payRight _ _ _ q1093 _ (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 q1044 _ q1107 q57 (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 q908 _ _ q57
        (@HeckeWeil.Money.payLeaf 6244432221103641536200496553458623893389443072 6244432221103641536200496553458623893389443072 q57)))
      have q1111 := HeckeWeil.Money.payLeft _ _ _ (q913 + q1088) _ q1110
      have q1113 := HeckeWeil.Money.payRight _ _ _ q913 _ (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 _ q1004 q914 _
        (@HeckeWeil.Money.payLeft 624443222110364153620049655345862389338944307200000000 _ _ q272 _ (@HeckeWeil.Money.payLeaf 624443222110364153620049655345862389338944307200000000 624443222110364153620049655345862389338944307200000000 _)))
      let q1114 := q1093 + (q1107 + (HeckeWeil.Money.scale 12488864442207283072400993106917247786778886144 q57 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
      have q1115 := HeckeWeil.Money.payRight _ _ _ q1103 _ (HeckeWeil.Money.payRight _ _ _ q1114 _ q1113)
      have q1116 := HeckeWeil.Money.payRight _ _ _ q1114 _ (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 _ q917 q913 q92
        (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 _ q916 q914 q92 (@HeckeWeil.Money.payRight 624443222110364153620049655345862389338944307200000000 q272 q915 _ q92 q996)))
      have q1119 := HeckeWeil.Money.payLeaf 0 6244432221103641536200496553458623893389443072 1
      have q1120 := HeckeWeil.Money.payLeft _ _ _ q901 _ (HeckeWeil.Money.payLeft _ _ _ q1099 _ q1119)
      let q1121 := HeckeWeil.Money.scale 14531758479358677082203412610373661470228480000000000000000000000000000000000000000000000000000000000000000316051324398211649482088792606265748913595088896 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q999 + q896
      let q1122 := q1114 + q918
      have q1123 := HeckeWeil.Money.payLeft _ _ _ q1122 _ (HeckeWeil.Money.payLeft _ _ _ q1121 _ q1120)
      have q1124 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 _ _ _ q57
        (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 q1108 q1114 q918 q57 q1110)) q1123
      have q1125 := HeckeWeil.Money.payRight _ _ _ q1100 _ (@HeckeWeil.Money.payLeft 799287324301266116633663558842703858353848713216 q1069 _ q896 _ (@HeckeWeil.Money.payLeft 799287324301266116633663558842703858353848713216 _ _ q999 _
        (@HeckeWeil.Money.payLeaf 14531758479358677082203412610373661470228479999999999999999999999999999999999999999999999999999999999999999516764000096945532848425233763561890559746375680 799287324301266116633663558842703858353848713216 _)))
      let q1126 := q1103 + q1122
      have q1127 := HeckeWeil.Money.payScale 6244432221103641536200496553458623893389443072 128 q1126 (q1100 + q1121 + q1122) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1122 _ q1125)
      have q1128 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1124 (HeckeWeil.Money.payNeg _ _ _ _ q1127)
      let q1129 := q1108 + q918
      have q1130 := HeckeWeil.Money.payScale 18350737 340282366920938463463374607431768211456 (HeckeWeil.Money.scale 0 1 + q1099 + q901 + q1121 + q1129) q1126 q752 q1128
      have q1131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (@HeckeWeil.Money.payLeft 18350737 q1079 _ q897 q10
        (@HeckeWeil.Money.payLeaf 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 18350737 q10))
      have q1132 := HeckeWeil.Money.payLeft _ _ _ q1121 _ (HeckeWeil.Money.payLeft _ _ _ q901 _ q1131)
      have q1134 := HeckeWeil.Money.payLeft _ _ _ q918 _
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q1045 _ q1093 q40
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q907 q1107 q1044 q40
        (@HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q40)))
      let q1135 := HeckeWeil.Money.scale 0 1 + q898 + q901
      let q1136 := q1135 + q1121
      have q1137 := HeckeWeil.Money.payLeaf 14531758479358677082203412610373661470228480000000000000000000000000000000000000000000000000000000000000000316051324398211649482088792606265748913595088896 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1138 := HeckeWeil.Money.payLeft _ _ _ q896 _ (HeckeWeil.Money.payLeft _ _ _ q999 _ q1137)
      let q1139 := q1094 + q918
      have q1140 := HeckeWeil.Money.payLeft _ _ _ q1139 _ (HeckeWeil.Money.payRight _ _ _ q1135 _ q1138)
      let q1141 := q1135 + (HeckeWeil.Money.scale 18016249916629086948068368590474967955537920000000000000000000000000000000000000000000000000000000000000000005527385474421803875667375483557720168759033856 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q999 + q896)
      have q1142 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 1 (q1136 + q1139) (q1141 + q1139)
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1140
      have q1143 := HeckeWeil.Money.payLeaf 0 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q850
      have q1144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1143
      have q1145 := HeckeWeil.Money.payLeft _ _ _ q1045 _ (HeckeWeil.Money.payRight _ _ _ q904 _ q1144)
      have q1146 := HeckeWeil.Money.payRight _ _ _ q1141 _ (HeckeWeil.Money.payLeft _ _ _ q918 _ q1145)
      have q1148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18016249916629086948068368590474967955537920000000000000000000000000000000000000000000000000000000000000000005527385474421803875667375483557720168759033856 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q930 _ q991)
      have q1149 := HeckeWeil.Money.payRight _ _ _ q1135 _ (HeckeWeil.Money.payLeft _ _ _ q896 _ q1148)
      let q1150 := q906 + q1045 + q918
      have q1151 := HeckeWeil.Money.payLeaf 18016249916629086948068368590474967955537920000000000000000000000000000000000000000000000000000000000000000005527385474421803875667375483557720168759033856 12488864442207283072400993106917247786778886144
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1152 := HeckeWeil.Money.payLeft _ _ _ q896 _ (HeckeWeil.Money.payLeft _ _ _ q931 _ q1151)
      have q1153 := HeckeWeil.Money.payLeft _ _ _ q1150 _ (HeckeWeil.Money.payRight _ _ _ q1135 _ q1152)
      let q1154 := q1135 + (HeckeWeil.Money.scale 18016249916629086948068368590474967955537920000000000000000000000000000000000000000000000000000000000000000018016249916629086948068368590474967955537920000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q931 + q896)
      have q1155 := HeckeWeil.Money.payScale 6244432221103641536200496553458623893389443072 2
        (q1135 + (HeckeWeil.Money.scale 18016249916629086948068368590474967955537920000000000000000000000000000000000000000000000000000000000000000005527385474421803875667375483557720168759033856 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q931 + q896) + q1150) (q1154 + q1150) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1153
      have q1156 := HeckeWeil.Money.payRight _ _ _ q1154 _ (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072 _ _ q918 _
        (@HeckeWeil.Money.payRight 6244432221103641536200496553458623893389443072 q1045 q909 q906 _ q1038))
      have q1160 := HeckeWeil.Money.payRight _ _ _ q1135 _
        (@HeckeWeil.Money.payLeft 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 q932 _ q896 _
        (@HeckeWeil.Money.payLeft 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 _ _ q931 _
        (@HeckeWeil.Money.payLeaf 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 9008124958314543474034184295237483977768960000000000000000000000000000000000000000000000000000000000000000009008124958314543474034184295237483977768960000 _)))
      let q1161 := q932 + q896
      let q1162 := q1135 + q1161 + q919
      have q1163 := HeckeWeil.Money.payScale 900812495831454347403418429523748397776896000000000000000000000000000000000000000000000000000000000000000000900812495831454347403418429523748397776896 10000 q1162 (q1154 + q919) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q919 _ q1160)
      have q1164 := HeckeWeil.Money.payLeft _ _ _ q1161 _
        (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 _ q899 q901 _
        (@HeckeWeil.Money.payLeft 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 _ _ q898 _
        (@HeckeWeil.Money.payLeaf 0 6244432221103641536200496553458623893389443072000000000000000000000000000000000000000000000000000000000000006244432221103641536200496553458623893389443072 _)))
      have q1165 := HeckeWeil.Money.payScale 900812495831454347403418429523748397776896000000000000000000000000000000000000000000000000000000000000000000900812495831454347403418429523748397776896 6932 q1162 (q902 + q1161 + q919) 1
        (HeckeWeil.Money.payLeft _ _ _ q919 _ q1164)
      have q1171 := fun (q857 : q18 = HeckeWeil.Money.scale 4000000 q14 → q21 = -q18 → q858 = -q859 → q87 = HeckeWeil.Money.scale 100 q10 → q860 = HeckeWeil.Money.scale 200000000 q14 → q24 = q861 → q850 = q862 → q525 ≤ q12 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) → q12 ≤ q10 → q87 ≤ q14 → q860 ≤ q859 → 0 < q525 → q24 < q40 → q40 ≤ q851 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
        (q863 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q752 ≤ q10) (q864 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q92) (q865 : q83 ≤ q57) (q866 : q24 < q40) (q867 : q83 = Real.log (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + q85) (q868 : q850 = q862) (q869 : q24 = q861) (q870 : 0 < q525) (q871 : q860 ≤ q859) (q872 : q87 ≤ q14) (q873 : q12 ≤ q10)
        (q874 : HeckeWeil.Money.scale 100000000 q92 = HeckeWeil.Money.scale 1 q85) (q875 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
        (q876 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q877 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
        (q878 : Real.log 1 = 0) (q879 : q525 ≤ q12) (q880 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q881 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q882 : q860 = HeckeWeil.Money.scale 200000000 q14) (q883 : q87 = HeckeWeil.Money.scale 100 q10) (q884 : q858 = -q859) (q885 : q21 = -q18) (q886 : q18 = HeckeWeil.Money.scale 4000000 q14) (q887 : @LT.lt ℝ _ 0 1) =>
        have q928 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q919 _ q903) q927 (HeckeWeil.Money.weakenEq _ _ q886) :); have q935 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payNeg 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q18
        (@HeckeWeil.Money.payLeft 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 _ _ q919 q18
        (@HeckeWeil.Money.payRight 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999999999999689476061076210154393578582877291971255163944960 q923 _ q926 q18
        (HeckeWeil.Money.payLeft _ _ _ q896 _ q891)))) q934 (HeckeWeil.Money.flipEq _ _ q885) :); have q946 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q919 _ q939) q945 (HeckeWeil.Money.weakenEq _ _ q884) :);
        have q947 := (HeckeWeil.Money.stepLL _ _ _ q928 (HeckeWeil.Money.stepLL _ _ _ q935 q946) :); have q959 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q956 q958 (HeckeWeil.Money.flipEq _ _ q883) :);
        have q974 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q972 (HeckeWeil.Money.payRight _ _ _ q971 _ q973) (HeckeWeil.Money.flipEq _ _ q882) :); have q986 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q982 q985 (@HeckeWeil.Money.flipEq _ _ q881) :);
        have q987 := (HeckeWeil.Money.stepLL _ _ _ q959 (HeckeWeil.Money.stepLL _ _ _ q974 q986) :); have q990 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q984 q989 (@HeckeWeil.Money.flipEq _ _ q880) :);
        have q995 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 6244432221103641536200496553458623893389443072 _) (HeckeWeil.Money.payLeft _ _ _ q994 _ q993) (HeckeWeil.Money.flipEq _ _ q878) :);
        have q1014 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1008 q1013 (@HeckeWeil.Money.weakenEq _ _ q874) :); have q1015 := (HeckeWeil.Money.stepLL _ _ _ q990 (HeckeWeil.Money.stepLL _ _ _ q995 q1014) :);
        have q1023 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1020 q1022 (HeckeWeil.Money.flipEq _ _ q869) :); have q1036 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1027 q1035 (HeckeWeil.Money.weakenEq _ _ q868) :);
        have q1048 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1043 (HeckeWeil.Money.payRight _ _ _ q1042 _ q1047) (@HeckeWeil.Money.flipEq q83 _ q867) :); have q1049 := (HeckeWeil.Money.stepLL _ _ _ q1023
        (HeckeWeil.Money.stepLL _ _ _ q1036 q1048) :); have q1050 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q947 q987) (HeckeWeil.Money.stepLL _ _ _ q1015 q1049) :); have q1060 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q1056 _ q1053) q1059 q879 :); have q1072 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1067 q1071 q875 :); have q1075 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (@HeckeWeil.Money.payLeft 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 _ _ q1065 q12
        (@HeckeWeil.Money.payLeft 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 _ q1061 q1070 q12 q1058))
        (HeckeWeil.Money.payLeft _ _ _ q1065 _ q1074) q873 :); have q1076 := (HeckeWeil.Money.stepLL _ _ _ q1060 (HeckeWeil.Money.stepLL _ _ _ q1072 q1075) :); have q1085 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1081 q1084 q872 :);
        have q1091 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1087 _ q1086) (HeckeWeil.Money.payRight _ _ _ q1087 _ q1090) q871 :); have q1096 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payZero 68296032173984524808223547075850563092166330485309439999999999999999999999999999999999999999999999999999993913730796783195087190350378788501219478505292471145594223 _)
        (HeckeWeil.Money.payLeft _ _ _ q1095 _ q1092) q870 :); have q1097 := (HeckeWeil.Money.stepLT _ _ _ q1085 (HeckeWeil.Money.stepLT _ _ _ q1091 q1096) :); have q1104 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1101
        (HeckeWeil.Money.payRight _ _ _ q1103 _ q1102) q866 :); have q1112 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1109 (HeckeWeil.Money.payRight _ _ _ q1103 _ q1111) q865 :); have q1117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1115
        (HeckeWeil.Money.payRight _ _ _ q1103 _ q1116) q864 :); have q1118 := (HeckeWeil.Money.stepTL _ _ _ q1104 (HeckeWeil.Money.stepLL _ _ _ q1112 q1117) :); have q1133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1130
        (HeckeWeil.Money.payLeft _ _ _ q1129 _ q1132) q863 :); have q1166 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1163 q1165 q876 :); have q1170 := (fun (q888 : q40 ≤ q851) => have q1147 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q1136 _ q1134) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1142 q1146) q888 :); have q1157 := (q857 q886 q885 q884 q883 q882 q869 q868 q879 q877 q875 q873 q872 q871 q870 q866 q888 :);
        have q1158 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q771 2) q887 q1157 :);
        have q1159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1150 _ q1149) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1155 q1156) q1158 :); have q1167 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q1133 q1147) (HeckeWeil.Money.stepLT _ _ _ q1159 q1166) :); have q1168 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1076 q1097) (HeckeWeil.Money.stepTT _ _ _ q1118 q1167) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1050 q1168) :) :); (HeckeWeil.Money.refuteLe _ _ q1170 :)
      let q1189 := HeckeWeil.Money.scale 72597504 q21
      have q1190 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payLeaf 0 72597504 q18)
      let q1191 := HeckeWeil.Money.scale 14519500800000000 q14
      let q1192 := q1191 + HeckeWeil.Money.scale 293569436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q1193 := HeckeWeil.Money.scale 1422911078472597504 q10
      let q1194 := HeckeWeil.Money.scale 1422911078472597504 q12
      let q1195 := HeckeWeil.Money.scale 1422911078472597504 q525 + q1194
      let q1196 := HeckeWeil.Money.scale 73392359 1 + q1193 + q1195
      have q1197 := HeckeWeil.Money.payRight _ _ _ q1196 _ (HeckeWeil.Money.payRight _ _ _ q1192 _ q1190)
      let q1198 := HeckeWeil.Money.scale 72597504 q24
      let q1199 := HeckeWeil.Money.scale 72597504 q858
      let q1200 := q1198 + q1199
      let q1201 := HeckeWeil.Money.scale 72597504 q850
      let q1202 := HeckeWeil.Money.scale 72597504 q859 + q1201
      let q1203 := HeckeWeil.Money.scale 72597504 q40
      let q1204 := HeckeWeil.Money.scale 72597504 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1203
      let q1205 := HeckeWeil.Money.scale 14229110784000000 q87
      let q1206 := HeckeWeil.Money.scale 72597504 q860
      let q1207 := q1205 + q1206
      let q1208 := q1204 + q1207
      let q1209 := q1200 + q1202 + q1208
      have q1210 := HeckeWeil.Money.payLeaf 14519500800000000 290390016000000 q14
      have q1211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 293569436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1210
      let q1212 := HeckeWeil.Money.scale 0 q18 + q1189
      have q1213 := HeckeWeil.Money.payRight _ _ _ q1196 _ (HeckeWeil.Money.payLeft _ _ _ q1212 _ q1211)
      let q1214 := HeckeWeil.Money.scale 14809890816000000 q14 + HeckeWeil.Money.scale 293569436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1215 := HeckeWeil.Money.payScale 72597504 4000000 (q1196 + (q1192 + q1212) + q1209) (q1196 + (q1214 + q1212) + q1209) q14 (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1213)
      have q1217 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 72597504 _ _ q1209 q18 (@HeckeWeil.Money.payRight 72597504 _ _ q1196 q18 (@HeckeWeil.Money.payRight 72597504 q1212 _ q1214 q18 q1190)))
      let q1218 := HeckeWeil.Money.scale 72597504 q18
      have q1219 := HeckeWeil.Money.payRight _ _ _ q1218 _ (HeckeWeil.Money.payLeaf 72597504 72597504 q21)
      have q1220 := HeckeWeil.Money.payRight _ _ _ q1196 _ (HeckeWeil.Money.payRight _ _ _ q1214 _ q1219)
      have q1222 := HeckeWeil.Money.payRight _ _ _ q1198 _ (HeckeWeil.Money.payLeaf 0 72597504 q858)
      have q1223 := HeckeWeil.Money.payLeft _ _ _ q1208 _ (HeckeWeil.Money.payLeft _ _ _ q1202 _ q1222)
      let q1224 := q1218 + HeckeWeil.Money.scale 145195008 q21
      let q1225 := q1214 + q1224
      let q1226 := q1196 + q1225
      have q1227 := HeckeWeil.Money.payLeft _ _ _ q1201 _ (HeckeWeil.Money.payLeaf 0 72597504 q859)
      let q1228 := q1198 + q941
      have q1229 := HeckeWeil.Money.payLeft _ _ _ q1208 _ (HeckeWeil.Money.payRight _ _ _ q1228 _ q1227)
      have q1230 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1226 _ q1229)
      have q1232 := HeckeWeil.Money.payLeaf 72597504 1422911078400000000 q10
      have q1233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73392359 1) _ q1232
      have q1234 := HeckeWeil.Money.payLeft _ _ _ q1225 _ (HeckeWeil.Money.payLeft _ _ _ q1195 _ q1233)
      let q1235 := q950 + q1201
      let q1236 := q1228 + q1235
      let q1237 := q1236 + q1208
      let q1238 := HeckeWeil.Money.scale 73392359 1 + HeckeWeil.Money.scale 72597504 q10 + q1195
      let q1239 := q1238 + q1225
      have q1240 := HeckeWeil.Money.payScale 14229110784000000 100 (q1239 + q1237) (q1226 + q1237) q10 (HeckeWeil.Money.payLeft _ _ _ q1237 _ q1234)
      have q1241 := HeckeWeil.Money.payLeaf 14229110784000000 14229110784000000 q87
      have q1242 := HeckeWeil.Money.payRight _ _ _ q1204 _ (HeckeWeil.Money.payLeft _ _ _ q1206 _ q1241)
      have q1243 := HeckeWeil.Money.payRight _ _ _ q1239 _ (HeckeWeil.Money.payRight _ _ _ q1236 _ q1242)
      have q1246 := HeckeWeil.Money.payRight _ _ _ q1238 _ (@HeckeWeil.Money.payLeft 14519500800000000 _ q1214 q1224 q14 (@HeckeWeil.Money.payLeft 14519500800000000 _ _ _ q14
        (@HeckeWeil.Money.payLeaf 290390016000000 14519500800000000 q14)))
      let q1247 := HeckeWeil.Money.scale 28458221568000000 q87
      let q1248 := q1236 + (q1204 + (q1247 + q1206))
      let q1249 := HeckeWeil.Money.scale 290390016000000 q14
      let q1250 := q1249 + HeckeWeil.Money.scale 293569436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q1251 := q1250 + q1224
      let q1252 := q1238 + q1251
      have q1253 := HeckeWeil.Money.payScale 72597504 200000000 (q1252 + q1248) (q1239 + q1248) q14 (HeckeWeil.Money.payLeft _ _ _ q1248 _ q1246)
      have q1254 := HeckeWeil.Money.payRight _ _ _ q1236 _ (@HeckeWeil.Money.payRight 72597504 _ _ q1204 q860 (@HeckeWeil.Money.payRight 72597504 q1206 _ q1247 q860 (@HeckeWeil.Money.payLeaf 72597504 72597504 q860)))
      have q1256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 73392359 1) _ (HeckeWeil.Money.payLeaf 0 72597504 q10)
      have q1257 := HeckeWeil.Money.payLeft _ _ _ q1251 _ (HeckeWeil.Money.payLeft _ _ _ q1195 _ q1256)
      let q1258 := q1247 + HeckeWeil.Money.scale 145195008 q860
      let q1259 := q1204 + q1258
      let q1260 := q1236 + q1259
      have q1261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 72597504 _ _ _ q21 (@HeckeWeil.Money.payRight 72597504 _ q1251 _ q21 (@HeckeWeil.Money.payRight 72597504 _ q1224 q1250 q21 q1219)))
        (HeckeWeil.Money.payLeft _ _ _ q1260 _ q1257)
      have q1262 := HeckeWeil.Money.payLeft _ _ _ q1235 _ (@HeckeWeil.Money.payLeft 72597504 q1198 _ q941 q24 (@HeckeWeil.Money.payLeaf 72597504 72597504 q24))
      let q1263 := HeckeWeil.Money.scale 73392359 1 + q150
      let q1264 := q1263 + q1195
      let q1265 := q1218 + q1189
      let q1266 := q1250 + q1265
      let q1267 := q1264 + q1266
      have q1268 := HeckeWeil.Money.payRight _ _ _ q1267 _ (HeckeWeil.Money.payLeft _ _ _ q1259 _ q1262)
      have q1270 := HeckeWeil.Money.payRight _ _ _ q950 _ (HeckeWeil.Money.payLeaf 0 72597504 q850)
      let q1271 := HeckeWeil.Money.scale 145195008 q24
      let q1272 := q1271 + q941
      have q1273 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (HeckeWeil.Money.payRight _ _ _ q1272 _ q1270)
      let q1274 := q950 + q1029
      have q1275 := HeckeWeil.Money.payRight _ _ _ (q1272 + q1274) _ (@HeckeWeil.Money.payLeft 72597504 q1204 _ q1258 _ (@HeckeWeil.Money.payLeft 72597504 _ _ q1203 _ (@HeckeWeil.Money.payLeaf 72597504 72597504 _)))
      let q1276 := HeckeWeil.Money.scale 145195008 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1203 + q1258
      have q1277 := HeckeWeil.Money.payLeft _ _ _ q1276 _ (@HeckeWeil.Money.payLeft 72597504 q1272 _ q1274 q858 (@HeckeWeil.Money.payRight 72597504 q941 q1199 q1271 q858 (HeckeWeil.Money.payLeaf 0 72597504 q858)))
      have q1278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1267 _ q1275) (HeckeWeil.Money.payRight _ _ _ q1267 _ q1277)
      have q1280 := HeckeWeil.Money.payLeft _ _ _ q1266 _ (@HeckeWeil.Money.payRight 1422911078472597504 _ q1195 q1263 q525 (@HeckeWeil.Money.payLeft 1422911078472597504 q544 _ q1194 q525
        (@HeckeWeil.Money.payLeaf 0 1422911078472597504 q525)))
      let q1281 := q1271 + q1199
      let q1282 := q1281 + q1274
      let q1283 := q1282 + q1276
      have q1284 := HeckeWeil.Money.payLeft _ _ _ q1266 _ (@HeckeWeil.Money.payRight 1422911078472597504 _ _ q1263 q12 (@HeckeWeil.Money.payRight 1422911078472597504 q1194 _ q544 q12
        (@HeckeWeil.Money.payLeaf 1422911078472597504 1422911078472597504 q12)))
      have q1287 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeaf 0 73392359 1)
      let q1288 := q544 + HeckeWeil.Money.scale 2845822156945195008 q12
      have q1289 := HeckeWeil.Money.payLeft _ _ _ q1266 _ (HeckeWeil.Money.payLeft _ _ _ q1288 _ q1287)
      let q1290 := HeckeWeil.Money.scale 0 1 + q150
      let q1291 := q1290 + q1288
      let q1292 := q1291 + q1266 + q1283
      have q1293 := HeckeWeil.Money.payScale 10589 6931 q1292 (q1263 + q1288 + q1266 + q1283) 1 (HeckeWeil.Money.payLeft _ _ _ q1283 _ q1289)
      have q1294 := HeckeWeil.Money.payRight _ _ _ q1291 _ (@HeckeWeil.Money.payLeft 105890000 q1250 _ q1265 _ (@HeckeWeil.Money.payRight 105890000 _ _ q1249 _ (@HeckeWeil.Money.payLeaf 293569436 105890000 _)))
      let q1295 := q1291 + (q1249 + HeckeWeil.Money.scale 399459436 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1265)
      let q1296 := q1295 + q1283
      have q1297 := HeckeWeil.Money.payScale 10589 10000 q1292 q1296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1283 _ q1294)
      have q1299 := HeckeWeil.Money.payRight _ _ _ q1282 _ (@HeckeWeil.Money.payLeft 72597504 q1204 _ q1258 _ (@HeckeWeil.Money.payLeft 72597504 _ _ q1203 _ (@HeckeWeil.Money.payLeaf 72597504 72597504 _)))
      let q1300 := q1282 + q1259
      let q1301 := q1295 + q1300
      have q1302 := HeckeWeil.Money.payScale 17724 4096 q1301 q1296 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ q1295 _ q1299)
      have q1303 := HeckeWeil.Money.payLeaf 399459436 115081932 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1304 := HeckeWeil.Money.payLeft _ _ _ q1265 _ (HeckeWeil.Money.payRight _ _ _ q1249 _ q1303)
      have q1305 := HeckeWeil.Money.payLeft _ _ _ q1300 _ (HeckeWeil.Money.payRight _ _ _ q1291 _ q1304)
      let q1306 := q1249 + HeckeWeil.Money.scale 514541368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1265
      have q1307 := HeckeWeil.Money.payScale 17724 6493 q1301 (q1291 + q1306 + q1300) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1305
      have q1309 := HeckeWeil.Money.payRight _ _ _ q1290 _ (@HeckeWeil.Money.payRight 1422911078472597504 q1194 _ q544 q12 (@HeckeWeil.Money.payLeaf 1422911078472597504 1422911078472597504 q12))
      have q1310 := HeckeWeil.Money.payLeft _ _ _ q1300 _ (HeckeWeil.Money.payLeft _ _ _ q1306 _ q1309)
      have q1311 := HeckeWeil.Money.payLeaf 0 1422911078472597504 q10
      have q1312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1311
      let q1313 := q544 + q1194
      have q1314 := HeckeWeil.Money.payLeft _ _ _ q1306 _ (HeckeWeil.Money.payLeft _ _ _ q1313 _ q1312)
      let q1316 := HeckeWeil.Money.scale 0 1 + q1193
      let q1317 := q1316 + q1313
      have q1318 := HeckeWeil.Money.payRight _ _ _ (q1317 + q1306) _ (@HeckeWeil.Money.payRight 14229110784000000 _ q1259 q1282 q87 (@HeckeWeil.Money.payRight 14229110784000000 _ q1258 q1204 q87
        (@HeckeWeil.Money.payLeft 14229110784000000 q1205 q1247 _ q87 q1241)))
      have q1319 := HeckeWeil.Money.payLeaf 290390016000000 14229110784000000 q14
      have q1320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 514541368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1319
      have q1321 := HeckeWeil.Money.payRight _ _ _ q1317 _ (HeckeWeil.Money.payLeft _ _ _ q1265 _ q1320)
      have q1322 := HeckeWeil.Money.payLeft _ _ _ (q1282 + (q1204 + (q1205 + HeckeWeil.Money.scale 145195008 q860))) _ q1321
      have q1325 := HeckeWeil.Money.payRight _ _ _ q1282 _ (@HeckeWeil.Money.payRight 72597504 q1207 _ q1204 q860 (@HeckeWeil.Money.payRight 72597504 q1206 _ q1205 q860 (@HeckeWeil.Money.payLeaf 72597504 72597504 q860)))
      let q1326 := q1191 + HeckeWeil.Money.scale 514541368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1265
      let q1327 := q1317 + q1326
      have q1328 := HeckeWeil.Money.payRight _ _ _ q1327 _ (@HeckeWeil.Money.payLeft 72597504 q1282 _ q1208 q859 (@HeckeWeil.Money.payRight 72597504 q1274 _ q1281 q859 (@HeckeWeil.Money.payLeft 72597504 q950 _ q1029 q859
        (HeckeWeil.Money.payLeaf 0 72597504 q859))))
      have q1330 := HeckeWeil.Money.payLeaf 0 1422911078472597504 q525
      have q1331 := HeckeWeil.Money.payRight _ _ _ q1316 _ (HeckeWeil.Money.payLeft _ _ _ q1194 _ q1330)
      let q1332 := HeckeWeil.Money.scale 72597504 q859 + q1029
      have q1333 := HeckeWeil.Money.payLeft _ _ _ (q1281 + q1332 + q1208) _ (HeckeWeil.Money.payLeft _ _ _ q1326 _ q1331)
      have q1335 := HeckeWeil.Money.payLeft _ _ _ q1199 _ (HeckeWeil.Money.payLeaf 72597504 72597504 q24)
      have q1336 := HeckeWeil.Money.payLeft _ _ _ q1208 _ (HeckeWeil.Money.payLeft _ _ _ q1332 _ q1335)
      let q1337 := q1316 + q1195
      let q1338 := q1337 + q1326
      have q1339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72597504 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 72597504 72597504 q40)
      let q1340 := q1200 + q1332
      have q1341 := HeckeWeil.Money.payRight _ _ _ q1340 _ (HeckeWeil.Money.payLeft _ _ _ q1207 _ q1339)
      have q1343 := HeckeWeil.Money.payLeaf 514541368 72597504 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1344 := HeckeWeil.Money.payLeft _ _ _ q1265 _ (HeckeWeil.Money.payRight _ _ _ q1191 _ q1343)
      let q1345 := q1340 + q1208
      have q1346 := HeckeWeil.Money.payLeft _ _ _ q1345 _ (HeckeWeil.Money.payRight _ _ _ q1337 _ q1344)
      let q1347 := q1337 + (q1191 + HeckeWeil.Money.scale 587138872 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1265)
      have q1348 := HeckeWeil.Money.payScale 72597504 1 (q1338 + q1345) (q1347 + q1345) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1346
      have q1349 := HeckeWeil.Money.payRight _ _ _ q1347 _ (@HeckeWeil.Money.payLeft 72597504 q1340 _ q1208 q850 (@HeckeWeil.Money.payRight 72597504 q1332 q1202 q1200 q850 (@HeckeWeil.Money.payRight 72597504 q1029 q1201 _ q850
        (HeckeWeil.Money.payLeaf 0 72597504 q850))))
      have q1351 := HeckeWeil.Money.payRight _ _ _ q1337 _ (@HeckeWeil.Money.payLeft 293569436 q1192 _ q1265 _ (@HeckeWeil.Money.payRight 293569436 _ _ q1191 _ (@HeckeWeil.Money.payLeaf 293569436 293569436 _)))
      let q1352 := q1192 + q1265
      have q1353 := HeckeWeil.Money.payScale 73392359 4 (q1337 + q1352 + q1209) (q1347 + q1209) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1351)
      have q1354 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (@HeckeWeil.Money.payLeft 73392359 q1316 _ q1195 _ (@HeckeWeil.Money.payLeft 73392359 _ _ q1193 _ (HeckeWeil.Money.payLeaf 0 73392359 1)))
      have q1360 := fun (q1172 : q18 = HeckeWeil.Money.scale 4000000 q14) (q1173 : q21 = -q18) (q1174 : q858 = -q859) (q1175 : q87 = HeckeWeil.Money.scale 100 q10) (q1176 : q860 = HeckeWeil.Money.scale 200000000 q14) (q1177 : q24 = q861)
        (q1178 : q850 = q862) (q1179 : q525 ≤ q12) (q1180 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1181 : HeckeWeil.Money.scale 4096 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1182 : q12 ≤ q10) (q1183 : q87 ≤ q14) (q1184 : q860 ≤ q859) (q1185 : 0 < q525) (q1186 : q24 < q40)
        (q1187 : q40 ≤ q851) => have q1216 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1197) q1215 (HeckeWeil.Money.weakenEq _ _ q1172) :); have q1221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1217
        (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1220) (HeckeWeil.Money.flipEq _ _ q1173) :); have q1231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1226 _ q1223) q1230 (HeckeWeil.Money.weakenEq _ _ q1174) :);
        have q1244 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1240 q1243 (HeckeWeil.Money.flipEq _ _ q1175) :); have q1245 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1216 q1221)
        (HeckeWeil.Money.stepLL _ _ _ q1231 q1244) :); have q1255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1253 (HeckeWeil.Money.payRight _ _ _ q1252 _ q1254) (HeckeWeil.Money.flipEq _ _ q1176) :);
        have q1269 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1261 q1268 (HeckeWeil.Money.flipEq _ _ q1177) :); have q1279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1267 _ q1273) q1278
        (HeckeWeil.Money.weakenEq _ _ q1178) :); have q1285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1283 _ q1280) (HeckeWeil.Money.payLeft _ _ _ q1283 _ q1284) q1179 :);
        have q1286 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1255 q1269) (HeckeWeil.Money.stepLL _ _ _ q1279 q1285) :); have q1298 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1293 q1297 q1180 :);
        have q1308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1302 q1307 q1181 :); have q1315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1310 (HeckeWeil.Money.payLeft _ _ _ q1300 _ q1314) q1182 :);
        have q1323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1318 q1322 q1183 :); have q1324 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1298 q1308) (HeckeWeil.Money.stepLL _ _ _ q1315 q1323) :);
        have q1329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1327 _ q1325) q1328 q1184 :); have q1334 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1422911078472597504 _) q1333 q1185 :);
        have q1342 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1338 _ q1336) (HeckeWeil.Money.payRight _ _ _ q1338 _ q1341) q1186 :); have q1350 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q1338 _ q1341) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1348 q1349) q1187 :); have q1359 := (fun (q1188 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
        have q1355 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1353 (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1354) q1188 :); have q1356 := (HeckeWeil.Money.stepTT _ _ _ q1342 (HeckeWeil.Money.stepLT _ _ _ q1350 q1355) :);
        have q1357 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1329 q1334) q1356 :); have q1358 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1245 q1286) (HeckeWeil.Money.stepTT _ _ _ q1324 q1357) :);
        (HeckeWeil.Money.crash _ q1358 :) :); (HeckeWeil.Money.refuteLt _ _ q1359 :)
      have q1361 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 2 0 q33) q832
      have q1362 := HeckeWeil.Money.DB.logPosLe _ _ q825 (HeckeWeil.Money.flipEq _ _ q830)
      have q1363 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q1371 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeaf 4096000 4096000 q31)
      have q1372 := HeckeWeil.Money.payRight _ _ _ q615 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q1371)
      have q1373 := HeckeWeil.Money.payLeft _ _ _ (q76 + (q90 + q736)) _ (HeckeWeil.Money.payRight _ _ _ q765 _ q1372)
      have q1374 := HeckeWeil.Money.payLeaf 20070670399918245845749357176187046947277855574425599995904000 4096000 q92
      have q1375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1374
      have q1376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 16384000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)))) _ q1375
      have q1377 := HeckeWeil.Money.payRight _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q90 _ q1376)
      have q1378 := HeckeWeil.Money.payRight _ _ _ (q765 + (q615 + (q39 + q505))) _ q1377
      have q1385 := fun (q1379 : q702 ≤ q91) (q1380 : q26 ≤ q702) => have q1384 := (fun (q1381 : q91 < q26) => have q1382 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q91 q26 (@HeckeWeil.Money.payRight 1 _ _ _ q91
        (@HeckeWeil.Money.payRight 1 _ _ _ q91 (HeckeWeil.Money.payLeaf 1 1 q91))) (@HeckeWeil.Money.payLeft 1 _ _ _ q26 (@HeckeWeil.Money.payLeaf 1 1 q26)) q1381) (@HeckeWeil.Money.payLe 1 _ _ _ q26 q702
        (@HeckeWeil.Money.payLeft 1 _ _ _ q26 (@HeckeWeil.Money.payLeaf 1 1 q26)) (@HeckeWeil.Money.payRight 1 _ _ _ q702 (@HeckeWeil.Money.payLeft 1 _ _ _ q702 (HeckeWeil.Money.payLeaf 0 1 q702))) q1380) :);
        have q1383 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q702 q91 (@HeckeWeil.Money.payRight 1 _ _ _ q702 (@HeckeWeil.Money.payLeft 1 _ _ _ q702 (HeckeWeil.Money.payLeaf 0 1 q702)))
        (@HeckeWeil.Money.payRight 1 _ _ _ q91 (@HeckeWeil.Money.payRight 1 _ _ _ q91 (HeckeWeil.Money.payLeaf 1 1 q91))) q1379) q1382 :); (HeckeWeil.Money.crash _ q1383 :) :); (HeckeWeil.Money.refuteLt _ _ q1384 :)
      have q1386 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.NormLemma.rr q702)
      have q1387 := HeckeWeil.Money.Translate.yes _ _ q1386 (And.right (dim_bounds u))
      have q1388 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q26) _ _ _ (HeckeWeil.Money.Bridge.right q91) q301 (HeckeWeil.Money.protectCut _ q1385 q726 q1387)
      have q1389 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1373 q1378 q1388
      have q1390 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payLeft 4096000 q41 _ q45 q40 (@HeckeWeil.Money.payLeaf 4096000 4096000 q40))
      have q1391 := HeckeWeil.Money.payRight _ _ _ q765 _ (HeckeWeil.Money.payRight _ _ _ q615 _ q1390)
      have q1392 := HeckeWeil.Money.payLeaf 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517754634000 4096000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))
      have q1393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1392
      have q1394 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payLeft _ _ _ q762 _ q1393)
      let q1395 := q615 + q47
      have q1396 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q1395 _ q1394)
      let q1397 := q16 + (HeckeWeil.Money.scale 20070670399918245845749357176187046947277855574425599995904000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2007067039991824584574935717618704694727785557442559999590399999999999999999999999999999999999999999999999822555403701026787660188390698902079809585951636517758730000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q762)
      have q1398 := HeckeWeil.Money.payScale 4096000 1 (q765 + q1395 + q96) (q1397 + q1395 + q96) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1396
      have q1399 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 4096000 _ q30 q22 q24 (@HeckeWeil.Money.payLeft 4096000 q453 q25 q29 q24 (@HeckeWeil.Money.payLeaf 0 4096000 q24)))
      have q1400 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payRight _ _ _ q1397 _ q1399)
      have q1407 := fun (q1 : ¬fractureV u (ParamV.D u) (X u) (radiusV u) ≤ fluxV u) => have q362 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q361 q1) :); have q363 := (HeckeWeil.Money.protectCut _ q322
        (HeckeWeil.Money.stepLT _ _ _ q323 q362) :); have q364 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q363) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q307)
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q313 q317) q364 :); have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (HeckeWeil.Money.payRight _ _ _ q309 _ q377) (@HeckeWeil.Money.weakenEq _ q71 (@HeckeWeil.Money.DB.sqrtLog q70
        (@HeckeWeil.Money.relax _ q70 q363))) :); have q391 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q390 q363) :); have q392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q309 _ q379)
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q385) (HeckeWeil.Money.weakenEq _ _ q391) :); have q393 := (HeckeWeil.Money.stepLL _ _ _ q365 (HeckeWeil.Money.stepLL _ _ _ q378 q392) :); have q394 := (HeckeWeil.Money.stepLL _ _ _ q264
        (HeckeWeil.Money.stepLL _ _ _ q304 q393) :); have q395 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q131 q188) q394 :); have q406 := (HeckeWeil.Money.protectCut _ q405 (HeckeWeil.Money.protectCut _ q390 q363)
        (Real.sqrt_nonneg q50) :); have q407 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q406) :); have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q397 q399) q407 :);
        have q448 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q446 q406 q447) :); have q449 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q448) :); have q495 := (HeckeWeil.Money.protectCut _ q494
        (HeckeWeil.Money.protectCut _ q390 q363) (HeckeWeil.Money.relax _ _ q406) :); have q496 := (HeckeWeil.Money.protectCut _ q483 (HeckeWeil.Money.protectCut _ q488 q495) :); have q497 := (HeckeWeil.Money.weakenEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q496) :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096000 _ _ q439 q43 (@HeckeWeil.Money.payRight 4096000 _ _ _ q43
        (@HeckeWeil.Money.payRight 4096000 _ q431 q458 q43 q416))) q478 q497 :); have q499 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q451 q460 q470) q498 :); have q500 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q433 q440 q449) q499 :); have q501 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q408 q429) q500 :); have q575 := (HeckeWeil.Money.protectCut _ q554
        (HeckeWeil.Money.DB.rpLog _ _ _ q555 q556) q570 (HeckeWeil.Money.DB.logPosLe _ _ q298 q462) (@HeckeWeil.Money.DB.rpPos _ _ (@HeckeWeil.Money.DB.Same.pos q10 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q10)
        (HeckeWeil.Money.protectCut _ q446 q406 q447))) q574 :); have q576 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q575) :); have q577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q518
        (HeckeWeil.Money.payRight _ _ _ q515 _ q521) q576 :); have q578 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q508 q510) q577 :); have q628 := (HeckeWeil.Money.stepLT _ _ _ q578
        (HeckeWeil.Money.stepTT _ _ _ q594 q627) :); have q671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q657 _ q662) q668 (HeckeWeil.Money.DB.logPosLt _ _ q670 q362) :);
        have q692 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q82) _ _ _ (HeckeWeil.Money.Bridge.right q10) q575 q691 :); have q693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q667 _ q675)
        (HeckeWeil.Money.payRight _ _ _ q667 _ q678) q692 :); have q694 := (HeckeWeil.Money.stepLT _ _ _ q658 (HeckeWeil.Money.stepTL _ _ _ q671 q693) :); have q756 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q753 q755
        (@HeckeWeil.Money.Bridge.tangent _ q10 q57 (HeckeWeil.Money.Bridge.right q10) 128 (HeckeWeil.Money.protectCut _ q446 q406 q447)) :); have q1364 := (HeckeWeil.Money.protectCut _ q1171 (HeckeWeil.Money.protectCut _ q1360)
        (@HeckeWeil.Money.Bridge.tangent _ q10 q57 (HeckeWeil.Money.Bridge.right q10) 128 (HeckeWeil.Money.protectCut _ q446 q406 q447)) q733 q692 q834 (HeckeWeil.Money.DB.mulLogP _ _ q575) (HeckeWeil.Money.DB.mulLogP _ _ q1361)
        (HeckeWeil.Money.DB.mulLogP _ _ q469) (@HeckeWeil.Money.DB.rpPos _ _ (@HeckeWeil.Money.DB.Same.pos q10 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q10) (HeckeWeil.Money.protectCut _ q446 q406 q447))) q1362
        (HeckeWeil.Money.DB.logPosLe _ _ q463 q466) (HeckeWeil.Money.DB.logPosLe _ _ q298 q462) (HeckeWeil.Money.DB.rpQ _ 0 99999999 q283) q626 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q570
        (@Real.log_exp _) q1363 (HeckeWeil.Money.DB.powLog (P u) 200000000) (HeckeWeil.Money.DB.powLog q9 100) (Real.log_inv q32) (Real.log_inv q17) (HeckeWeil.Money.DB.powLog (P u) 4000000) HeckeWeil.Money.DB.onePos :);
        have q1365 := (HeckeWeil.Money.protectCut _ q856 q1364 (HeckeWeil.Money.DB.addPN _ _ q469 q422) :); have q1366 := (HeckeWeil.Money.protectCut _ q848 (HeckeWeil.Money.NormLemma.rr q35) q1365 :);
        have q1367 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q35) _ q838 _ (@HeckeWeil.Money.Bridge.dyadic _ q23 q24 (HeckeWeil.Money.Bridge.right q23) 1) (HeckeWeil.Money.DB.addPN _ _ q469 q422) q1366 :);
        have q1368 := (HeckeWeil.Money.protectCut _ q792 HeckeWeil.Money.LogConst.lower q834 q1367 :); have q1369 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q771 1) HeckeWeil.Money.DB.onePos q1368 :); have q1370 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q751 _ q759) q770 q1369 :);
        have q1401 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q1391) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1398 q1400) q1367 :); have q1402 := (HeckeWeil.Money.stepTT _ _ _ q1370
        (HeckeWeil.Money.stepLT _ _ _ q1389 q1401) :); have q1403 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q734 q756) q1402 :); have q1404 := (HeckeWeil.Money.stepTT _ _ _
        (HeckeWeil.Money.stepLT _ _ _ q648 q694) q1403 :); have q1405 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q501 q628) q1404 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q395 q1405) :)
      exact q0 (Classical.byContradiction q1407)); intro he)
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h₂ a b hab
  exact ⟨U,V,hU,hU',hUV,hX.trans he,hY.trans he⟩

open Op

private lemma gap_cellV (j k : Fin (rowsV u)) (r : ℝ) :
    gap (((t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k).map
      (cut (c.foilV m l) (r - halfV u k))) (cut (c.foilV m l) (r - blurV u - halfV u j)) ≤
      fluxV u + fluxV u + fluxV u := by
  have eqn : (t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k =
      t.act (block W.coarseProbe j * W.testO J l i β axis * block W.coarseProbe k) := by
    rw [t.act_mul ((rat_block ..).mul (W.testO_good ..).rat) (rat_block ..),
      t.act_mul (rat_block ..) (W.testO_good ..).rat]
    rfl
  rw [eqn]
  rcases lt_or_ge k j with h|h
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q1 := Flow.zero (@WorkshopV.testO_flow u D s W J i axis M l β) h
     have q2 := @Tape.fullR (ActDataV.script D) S t
     have q3 := @instFThOfFlagTheory (Cut t.Reg) qi1
     have q4 := @congrArg _ Prop _ _ (fun _a => gap (Hom.map (t.act _a) (cut (foilV c m l) (r - halfV u k))) (cut (foilV c m l) (r - blurV u - halfV u j)) ≤ fluxV u + fluxV u + fluxV u) q1
     have q5 := @Tape.act_zero _ _ _ (@Tape.Valid.toRegister _ _ _ qi2)
     have q6 := @congrArg _ Prop _ _ (fun _a => gap (Hom.map _a (cut (foilV c m l) (r - halfV u k))) (cut (foilV c m l) (r - blurV u - halfV u j)) ≤ fluxV u + fluxV u + fluxV u) q5
     have q7 := @Hom.zero_map t.catR t.Reg t.Reg (cut (foilV c m l) (r - halfV u k))
     have q8 := @congrArg _ Prop _ _ (fun _a => gap _a (cut (foilV c m l) (r - blurV u - halfV u j)) ≤ fluxV u + fluxV u + fluxV u) q7
     have q9 := @bot_le (Cut t.Reg) Cut.instValLat.toSemilatticeInf.toLE Cut.instBoundedOrder.toOrderBot (cut (foilV c m l) (r - blurV u - halfV u j))
     have q10 := @congrArg _ Prop _ _ (fun _a => _a ≤ fluxV u + fluxV u + fluxV u) (gap_of_le q9)
     have q12 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (160 * A))
     have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 159) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q14 := HeckeWeil.Money.NormLemma.qp_mul 159 0 1999 0 319999 0 rfl
     have q15 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 160 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 160 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q13 q14)
     have q16 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q15
     have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q16 (HeckeWeil.Money.NormLemma.rpnat (P u) 319999)
     have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (160 * A)) q17
     have q19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q18)
     have q20 := HeckeWeil.Money.NormLemma.ti1' ((P u ^ 320000)⁻¹)
     have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q12 (HeckeWeil.Money.NormLemma.tr _ _ _ q19 q20)
     have q22 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q21 q21
     have q23 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q22 q21
     have q24 := HeckeWeil.Money.Translate.r_le _ (fluxV u + fluxV u + fluxV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q23
     have q26 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (P u ^ 320000)) (HeckeWeil.Money.DB.evenNN (P u) 160000)
     have q27 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.addNN _ _ q26 q26) q26
     have q28 := fun (q11 : ¬0 ≤ fluxV u + fluxV u + fluxV u) => have q25 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q24 q11) :); (HeckeWeil.Money.badPair _ _ q25 q27 :)
     have q29 := Eq.mpr (_root_.id q10) (Classical.byContradiction q28)
     have q30 := Eq.mpr (_root_.id q6) (Eq.mpr (_root_.id q8) q29)
     exact Eq.mpr (_root_.id q4) q30)
  rw [W.testO_eq, ← FrameV.twist_block]
  obtain ⟨rel,hl,he⟩ := c.formal_matchV hm J l W i β axis hβ
  have hv := W.frameO_valid J i axis
  refine c.gap_foilV hm l W.pos he ?_ (((good_block ..).mul hv.good).mul (good_block ..))
    (((pure_block ..).mul hv.pure).mul (pure_block ..))
    ((W.frameO_flow .. |>.cost h).trans ?_) ?_
  · simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [tilt_strictAnti.antitone h]

  · rw [depthV,depthV,← mul_sub,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (fund_posV _ W.pos).le
    simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [show 0 ≤ blurV u by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A))
                                        have q3 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                        have q4 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
                                        have q5 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q3 q4)
                                        have q6 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q5
                                        have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q6 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
                                        have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q7
                                        have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q8)
                                        have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.ti1' ((P u ^ 88000)⁻¹))
                                        have q11 := HeckeWeil.Money.Translate.r_le _ (blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q2 q10)
                                        have q13 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (P u ^ 88000)) (HeckeWeil.Money.DB.evenNN (P u) 44000)
                                        have q14 := fun (q1 : ¬0 ≤ blurV u) => have q12 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q11 q1) :); (HeckeWeil.Money.badPair _ _ q12 q13 :)
                                        exact Classical.byContradiction q14)]
  · rw [wet_mul _ ((pure_block ..).mul hv.pure) (pure_block ..),
      wet_mul _ (pure_block ..) hv.pure]
    exact (hl.mask_left _).mask_right _

set_option maxHeartbeats 4000000 in
lemma movement_foilV : movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q5 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
   have q6 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
   have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (HeckeWeil.Money.NormLemma.tr _ _ _ q5 q6)
   have q8 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q7
   have q9 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q8
   have q10 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
   have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q9 q10)
   have q12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q11
   have q13 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
   have q14 := HeckeWeil.Money.Translate.r_le _ r0 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13)
   have q16 := HeckeWeil.Money.NormLemma.qp_pos 6399999999999999999999 0
   have q18 := fun (q2 : ¬0 ≤ r0) => have q15 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q14 q2) :); (HeckeWeil.Money.badPair _ _ q15 (HeckeWeil.Money.relax _ _ q16) :)
   have q19 := @neg_le_self _ _ _ q1 _ (Classical.byContradiction q18)
   let q21 := rowsV u
   have q26 := Mathlib.Meta.NormNum.instAtLeastTwo 0
   have q27 := Mathlib.Meta.NormNum.isNat_ofNat _ (@Eq.refl ℝ 2)
   have q28 := @congrArg _ Prop _ _ (fun _a => C0 ^ Nat.rawCast 1 * Nat.rawCast 1 = C0 ^ Nat.rawCast 1 * _a :) (Eq.symm (@rfl ℝ (Nat.rawCast 1)))
   have q29 := Mathlib.Tactic.Ring.Common.atom_pf _ (@rfl ℕ (Nat.rawCast 1)) (Eq.mpr (_root_.id q28) rfl)
   have q30 := @Mathlib.Meta.NormNum.IsNat.of_raw ℝ Real.instCommSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne 2
   have q31 := @Mathlib.Meta.NormNum.IsNat.of_raw ℝ Real.instCommSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne 1
   have q32 := Mathlib.Meta.NormNum.IsNat.to_raw_eq (Mathlib.Meta.NormNum.isNat_mul rfl q30 q31 rfl)
   have q33 := Mathlib.Tactic.Ring.Common.mul_pf_right C0 (Nat.rawCast 1) q32
   have q34 := @Mathlib.Tactic.Ring.Common.mul_zero ℝ Real.instCommSemiring (Nat.rawCast 2)
   have q35 := Mathlib.Tactic.Ring.Common.mul_add q33 q34 (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)
   have q36 := Mathlib.Tactic.Ring.Common.add_mul q35 (@Mathlib.Tactic.Ring.Common.zero_mul ℝ _ _) (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)
   have q37 := Mathlib.Tactic.Ring.Common.mul_congr (Mathlib.Tactic.Ring.cast_pos q27) q29 q36
   have q38 := Mathlib.Meta.NormNum.isInt_neg (@Eq.refl (ℝ → ℝ) Neg.neg) (Mathlib.Meta.NormNum.IsNat.to_isInt q30) (@Eq.refl ℤ (Int.negOfNat 2))
   have q39 := Mathlib.Tactic.Ring.Common.neg_mul C0 (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_raw_eq q38)
   have q40 := @Mathlib.Tactic.Ring.Common.neg_zero ℝ Real.commRing
   have q41 := Mathlib.Tactic.Ring.Common.neg_congr q37 (Mathlib.Tactic.Ring.Common.neg_add q39 q40)
   have q42 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q43 := Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat _ q42)
   have q44 := Mathlib.Tactic.Ring.cast_pos (Mathlib.Meta.NormNum.isNat_ofNat _ q42)
   have q45 := Mathlib.Meta.NormNum.IsNat.to_raw_eq (Mathlib.Meta.NormNum.isNat_mul rfl q31 q31 rfl)
   have q46 := @Mathlib.Tactic.Ring.Common.mul_zero ℝ Real.instCommSemiring (Nat.rawCast 1)
   have q47 := @Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ Real.instCommSemiring (Nat.rawCast 1 + 0)
   have q48 := @Mathlib.Tactic.Ring.Common.zero_mul ℝ Real.instCommSemiring (Nat.rawCast 1 + 0)
   have q49 := Mathlib.Tactic.Ring.Common.add_mul (Mathlib.Tactic.Ring.Common.mul_add q45 q46 q47) q48 q47
   have q55 := @congrArg _ Prop _ _ (fun _a => r0 ^ Nat.rawCast 1 * Nat.rawCast 1 = r0 ^ Nat.rawCast 1 * _a :) (Eq.symm (@rfl ℝ (Nat.rawCast 1)))
   have q56 := Mathlib.Tactic.Ring.Common.atom_pf _ (@rfl ℕ (Nat.rawCast 1)) (Eq.mpr (_root_.id q55) rfl)
   have q57 := Mathlib.Tactic.Ring.Common.mul_congr (Mathlib.Tactic.Ring.cast_pos q27) q56 (@Mathlib.Tactic.Ring.Common.add_mul ℝ _ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.mul_add ℝ _ _ _ _ _ _ _
     (@Mathlib.Tactic.Ring.Common.mul_pf_right ℝ _ _ _ _ _ _ q32) q34 (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) (@Mathlib.Tactic.Ring.Common.zero_mul ℝ _ _) (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _))
   have q58 := Mathlib.Tactic.Ring.Common.neg_congr q57 (@Mathlib.Tactic.Ring.Common.neg_add ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.neg_mul ℝ _ _ _ _ _ (Mathlib.Meta.NormNum.IsInt.to_raw_eq q38)) q40)
   have q59 := @Mathlib.Meta.NormNum.IsInt.of_raw ℝ inferInstance (Int.negOfNat 2)
   have q60 := Mathlib.Meta.NormNum.isInt_neg (@Eq.refl (ℝ → ℝ) Neg.neg) q59 (@Eq.refl ℤ (Int.ofNat 2))
   have q61 := Mathlib.Meta.NormNum.IsNat.to_raw_eq (Mathlib.Meta.NormNum.IsInt.to_isNat q60)
   have q62 := Mathlib.Tactic.Ring.Common.neg_mul r0 (Nat.rawCast 1) q61
   have q63 := @Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ Real.instCommSemiring (r0 ^ Nat.rawCast 1 * Nat.rawCast 2 + 0 :)
   have q67 := Mathlib.Meta.NormNum.isInt_neg (@Eq.refl (ℝ → ℝ) Neg.neg) (Mathlib.Meta.NormNum.IsNat.to_isInt q31) (@Eq.refl ℤ (Int.negOfNat 1))
   have q68 := Mathlib.Tactic.Ring.Common.neg_mul r0 (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_raw_eq q67)
   have q69 := @Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ Real.instCommSemiring (r0 ^ Nat.rawCast 1 * Int.rawCast (Int.negOfNat 1) + 0 :)
   have q70 := Mathlib.Tactic.Ring.Common.add_pf_add_lt (C0 ^ Nat.rawCast 1 * Nat.rawCast 2 :) q69
   have q71 := Mathlib.Tactic.Ring.Common.sub_pf (Mathlib.Tactic.Ring.Common.neg_add q68 q40) q70
   have q72 := Mathlib.Tactic.Ring.Common.sub_congr (@Mathlib.Tactic.Ring.Common.mul_congr ℝ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.cast_pos ℝ _ _ 2 (@Mathlib.Meta.NormNum.isNat_ofNat ℝ _ _ 2 (@Eq.refl ℝ 2))) q29 q36) q56 q71
   have q73 := Mathlib.Meta.NormNum.isInt_add (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) q59 (Mathlib.Meta.NormNum.IsNat.to_isInt q30) (@Eq.refl ℤ (Int.ofNat 0))
   have q74 := Mathlib.Tactic.Ring.Common.add_overlap_pf_zero C0 (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_isNat q73)
   have q75 := @Mathlib.Meta.NormNum.IsNat.of_raw ℝ Mathlib.Meta.NormNum.instAddMonoidWithOne 2
   have q76 := @Mathlib.Meta.NormNum.IsInt.of_raw ℝ inferInstance (Int.negOfNat 1)
   have q77 := Mathlib.Meta.NormNum.isInt_add (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) (Mathlib.Meta.NormNum.IsNat.to_isInt q75) q76 (@Eq.refl ℤ (Int.ofNat 1))
   have q78 := Mathlib.Meta.NormNum.IsNat.to_raw_eq (Mathlib.Meta.NormNum.IsInt.to_isNat q77)
   have q79 := Mathlib.Tactic.Ring.Common.add_overlap_pf r0 (Nat.rawCast 1) q78
   have q80 := @Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ Real.instCommSemiring 0
   have q81 := Mathlib.Tactic.Ring.Common.add_pf_add_overlap q79 q80
   have q86 := Mathlib.Meta.NormNum.isInt_add (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) (Mathlib.Meta.NormNum.IsNat.to_isInt q31) q76 (@Eq.refl ℤ (Int.ofNat 0))
   have q88 := @Mathlib.Meta.NormNum.IsNat.of_raw ℝ Mathlib.Meta.NormNum.instAddMonoidWithOne 1
   have q89 := Mathlib.Meta.NormNum.isInt_add (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) (Mathlib.Meta.NormNum.IsNat.to_isInt q88) q76 (@Eq.refl ℤ (Int.ofNat 0))
   have q90 := Mathlib.Tactic.Ring.Common.add_overlap_pf_zero r0 (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_isNat q89)
   have q91 := Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero q90 q80
   have q93 := @Nat.cast_zero ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q94 := Mathlib.Tactic.Ring.cast_zero (Mathlib.Meta.NormNum.isNat_ofNat _ q93)
   have q96 := Mathlib.Meta.NormNum.IsNat.to_isNNRat (Mathlib.Meta.NormNum.isNat_ofNat _ q42)
   have q97 := @FloorSemiring.instCharZero ℝ Real.semiring Real.partialOrder FloorRing.toFloorSemiring
   have q98 := Mathlib.Meta.NormNum.isNat_ofNat _ (@Eq.refl ℝ 2)
   have q99 := @Mathlib.Meta.NormNum.isNNRat_inv_pos _ _ q97 _ _ _ (Mathlib.Meta.NormNum.IsNat.to_isNNRat q98)
   have q100 := @Mathlib.Meta.NormNum.isNNRat_mul _ _ _ _ _ _ _ _ _ _ 2 _ rfl q96 q99 rfl rfl
   have q101 := @Nat.cast_one ℝ Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
   have q102 := Mathlib.Meta.NormNum.IsNNRat.to_eq (Mathlib.Meta.NormNum.isNNRat_div q100) q101 rfl
   have q104 := Mathlib.Meta.NormNum.IsNat.to_isNNRat (Mathlib.Meta.NormNum.isNat_ofNat _ q42)
   have q105 := Mathlib.Meta.NormNum.isNat_ofNat _ (@Eq.refl ℝ 2)
   have q106 := @Mathlib.Meta.NormNum.isNNRat_inv_pos _ _ q97 _ _ _ (Mathlib.Meta.NormNum.IsNat.to_isNNRat q105)
   have q107 := @Mathlib.Meta.NormNum.isNNRat_mul _ _ _ _ _ _ _ _ _ _ 2 _ rfl q104 q106 rfl rfl
   have q108 := Mathlib.Meta.NormNum.IsNNRat.to_eq (Mathlib.Meta.NormNum.isNNRat_div q107) q101 rfl
   have q113 := Mathlib.Tactic.CancelDenoms.neg_subst (@rfl ℝ (2 * C0))
   have q114 := @Mathlib.Meta.NormNum.isNNRat_mul _ _ _ _ _ _ _ _ _ _ 1 _ rfl (Mathlib.Meta.NormNum.IsNat.to_isNNRat q27) q106 rfl rfl
   have q115 := Mathlib.Meta.NormNum.IsNat.to_isNNRat (Mathlib.Meta.NormNum.IsNNRat.to_isNat q114)
   have q116 := Mathlib.Meta.NormNum.IsNNRat.to_isNat (Mathlib.Meta.NormNum.isNNRat_div q115)
   have q117 := Mathlib.Meta.NormNum.isNat_eq_true q116 (Mathlib.Meta.NormNum.isNat_ofNat _ q42)
   have q118 := Mathlib.Meta.NormNum.isNat_mul rfl (Mathlib.Meta.NormNum.isNat_ofNat _ q42) q27 rfl
   have q119 := Mathlib.Tactic.CancelDenoms.div_subst (@rfl ℝ (1 * 1)) q117 (Mathlib.Meta.NormNum.isNat_eq_true q118 q27)
   have q120 := Mathlib.Meta.NormNum.isNat_mul rfl q27 (Mathlib.Meta.NormNum.isNat_ofNat _ q42) rfl
   have q122 := Mathlib.Tactic.CancelDenoms.neg_subst (@rfl ℝ (2 * r0))
   have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q128 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
     (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
     (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q129 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 6399999999999999999999 0)
   have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6400000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 6400000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6400000000000000000000 _))) q128 q129
   have q131 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
     (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)))
     (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
   have q132 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.qVal 199999999999999999999 0)
   have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q131 (@HeckeWeil.Money.payScale 1 200000000000000000000 _ _ _ (@HeckeWeil.Money.payLeft 200000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 200000000000000000000 _))) q132
   have q134 := HeckeWeil.Money.Translate.r_le (2 * C0) r0 _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 1) q11)
     (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl)) (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13)
   have q136 := HeckeWeil.Money.payLeaf 1 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)) _ q136
   have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q137
   have q139 := HeckeWeil.Money.payLeaf 0 1 (HeckeWeil.Money.NormLemma.qp 199999999999999999999 0)
   have q140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) _ q139
   have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6400000000000000000000 1) _ q140
   have q144 := fun (q126 : ¬2 * C0 ≤ r0) => have q135 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q134 q126) :); have q142 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 6199999999999999999999 _ _ _ _ _
     (@HeckeWeil.Money.payZero 6200000000000000000000 _) (@HeckeWeil.Money.payLeft 6200000000000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 200000000000000000000 6200000000000000000000 _)) HeckeWeil.Money.DB.onePos)
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q138 q141 q135) :); have q143 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q130 q133) q142 :); (HeckeWeil.Money.crash _ q143 :)
   have q145 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ Real.instIsOrderedRing _ _ (Classical.byContradiction q144)
   have q158 := Mathlib.Tactic.Ring.Common.sub_congr (@Mathlib.Tactic.Ring.Common.mul_congr ℝ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.cast_pos ℝ _ _ 2 (@Mathlib.Meta.NormNum.isNat_ofNat ℝ _ _ 2 (@Eq.refl ℝ 2))) q29 q36) q56
     (@Mathlib.Tactic.Ring.Common.sub_pf ℝ _ _ _ _ _ (Mathlib.Tactic.Ring.Common.neg_add q68 q40) (@Mathlib.Tactic.Ring.Common.add_pf_add_gt ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)))
   have q159 := Mathlib.Meta.NormNum.isInt_add (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) (Mathlib.Meta.NormNum.IsNat.to_isInt q30) q76 (@Eq.refl ℤ (Int.ofNat 1))
   have q160 := Mathlib.Meta.NormNum.IsNat.to_raw_eq (Mathlib.Meta.NormNum.IsInt.to_isNat q159)
   have q161 := Mathlib.Tactic.Ring.Common.add_overlap_pf r0 (Nat.rawCast 1) q160
   have q171 := Mathlib.Meta.NormNum.isNat_ofNat _ (@Eq.refl ℝ 2)
   have q187 := @Tape.fullR (ActDataV.script D) S t
   have q188 := @instFThOfFlagTheory (Cut t.Reg) qi1
   have q189 : (∀ (q20 : Fin q21), InCap (-r0) r0 (HeckeWeil.AR.shift (foilV c m l) (halfV u q20))) := fun (q20 : Fin q21) => have q22 := (InCap.shift (@cap_foilV _ qi1 _ _ _ qi2 m s c M l) (halfV u q20) :); let q24 := (tilt q21 q20 :);
     let q25 := (1 / 2 * q24 :); have q50 := (@congrArg _ Prop _ _ (fun _a => q24 ^ Nat.rawCast 1 * Nat.rawCast 1 = q24 ^ Nat.rawCast 1 * _a :) (Eq.symm (@rfl ℝ (Nat.rawCast 1))) :); have q51 := (Mathlib.Tactic.Ring.Common.atom_pf _ (@rfl ℕ
     (Nat.rawCast 1)) (Eq.mpr (_root_.id q50) rfl) :); have q52 := (Mathlib.Tactic.Ring.Common.mul_congr q43 q51 (@Mathlib.Tactic.Ring.Common.add_mul ℝ _ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.mul_add ℝ _ _ _ _ _ _ _
     (@Mathlib.Tactic.Ring.Common.mul_pf_right ℝ _ _ _ _ q24 _ q45) q46 (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) (@Mathlib.Tactic.Ring.Common.zero_mul ℝ _ _) (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) :);
     have q53 := (Mathlib.Tactic.Ring.Common.mul_congr (Mathlib.Tactic.Ring.Common.mul_congr q43 q44 q49) q52 (@Mathlib.Tactic.Ring.Common.add_mul ℝ _ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.mul_add ℝ _ _ _ _ _ _ _
     (@Mathlib.Tactic.Ring.Common.mul_pf_right ℝ _ _ _ _ q24 _ q45) q46 (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) (@Mathlib.Tactic.Ring.Common.zero_mul ℝ _ _) (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) :);
     have q54 := (Mathlib.Tactic.Ring.Common.add_congr q41 q53 (@Mathlib.Tactic.Ring.Common.add_pf_add_lt ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ _ _)) :); have q64 := (Mathlib.Tactic.Ring.Common.add_pf_add_lt
     (q24 ^ Nat.rawCast 1 * Nat.rawCast 1 :) q63 :); have q65 := (Mathlib.Tactic.Ring.Common.add_pf_add_lt (C0 ^ Nat.rawCast 1 * Int.rawCast (Int.negOfNat 2) :) q64 :); have q66 := (Mathlib.Tactic.Ring.Common.sub_pf
     (Mathlib.Tactic.Ring.Common.neg_add q62 q40) q65 :); have q82 := (Mathlib.Tactic.Ring.Common.add_pf_add_lt (q24 ^ Nat.rawCast 1 * Nat.rawCast 1 :) q81 :); have q83 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero q74 q82 :);
     have q84 := (Mathlib.Tactic.Ring.Common.add_congr (Mathlib.Tactic.Ring.Common.sub_congr q54 q58 q66) q72 q83 :); have q85 := (Mathlib.Tactic.Ring.Common.sub_congr (@Mathlib.Tactic.Ring.Common.neg_congr ℝ _ _ _ _ q56
     (Mathlib.Tactic.Ring.Common.neg_add q68 q40)) q51 (@Mathlib.Tactic.Ring.Common.sub_pf ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.neg_add ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.neg_mul ℝ _ q24 _ _ _
     (Mathlib.Meta.NormNum.IsInt.to_raw_eq q67)) q40) (@Mathlib.Tactic.Ring.Common.add_pf_add_gt ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _))) :); have q87 := (Mathlib.Tactic.Ring.Common.add_overlap_pf_zero q24
     (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_isNat q86) :); have q92 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero q87 q91 :); have q95 := (Mathlib.Tactic.Ring.of_eq (Mathlib.Tactic.Ring.Common.add_congr q84 q85 q92) q94 :);
     have q103 := (congrFun' (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul q102) q24 :); have q109 := (congrFun' (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul q108) q24 :); have q110 := (@congrArg _ ℝ _ _ (HAdd.hAdd (-C0)) (Eq.trans q103 q109) :);
     have q111 := (@congrArg _ (ℝ → ℝ) _ _ HSub.hSub (Eq.trans q110 (@congrArg ℝ ℝ _ _ _ q109)) :); have q112 := (Eq.trans (congrFun' q111 (-r0)) (@congrFun' ℝ ℝ _ _ (@congrArg ℝ _ _ _ _ (@congrArg ℝ ℝ _ _ _ q109)) _) :);
     have q121 := (Mathlib.Tactic.CancelDenoms.mul_subst q119 (@rfl ℝ (1 * q24)) (Mathlib.Meta.NormNum.isNat_eq_true q120 q27) :); have q123 := (Mathlib.Tactic.CancelDenoms.sub_subst
     (Mathlib.Tactic.CancelDenoms.add_subst q113 q121) q122 :); have q124 := (Mathlib.Tactic.CancelDenoms.derive_trans q112 q123 :); have q147 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ Real.instIsOrderedRing _ _
     (@tilt_large q21 q20) :); have q150 := (fun (q23 : -C0 + q25 < -r0) => have q125 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q124) (@Mathlib.Tactic.Linarith.mul_neg ℝ _ _ Real.instIsStrictOrderedRing _ _
     (@Mathlib.Tactic.Linarith.sub_neg_of_lt ℝ _ _ Real.instIsOrderedRing _ _ q23) (@Mathlib.Meta.NormNum.isNat_lt_true ℝ _ _ Real.instIsOrderedRing (@FloorSemiring.instCharZero ℝ _ _ _) _ _ 0 2 (Mathlib.Meta.NormNum.isNat_ofNat _ q93)
     (@Mathlib.Meta.NormNum.isNat_ofNat ℝ _ _ 2 (@Eq.refl ℝ 2)) rfl)) :); have q146 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ Real.instIsStrictOrderedRing _ _ _ q125 q145 :);
     have q148 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ Real.instIsStrictOrderedRing _ _ q146 q147 :); have q149 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q95) q148 :); (Mathlib.Tactic.Linarith.lt_irrefl q149 :) :);
     have q151 := (@_root_.id (-r0 ≤ -C0 + halfV u q20) (le_of_not_gt q150) :); have q153 := (Mathlib.Tactic.Ring.Common.neg_mul q24 (Nat.rawCast 1) (Mathlib.Meta.NormNum.IsInt.to_raw_eq q67) :);
     have q154 := (Mathlib.Tactic.Ring.Common.neg_add q39 (Mathlib.Tactic.Ring.Common.neg_add q153 q40) :); have q155 := (@Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ Real.instCommSemiring (C0 ^ Nat.rawCast 1 * Int.rawCast
     (Int.negOfNat 2) + (q24 ^ Nat.rawCast 1 * Int.rawCast (Int.negOfNat 1) + 0) :) :); have q156 := (Mathlib.Tactic.Ring.Common.add_pf_add_lt (r0 ^ Nat.rawCast 1 * Nat.rawCast 2 :) q155 :);
     have q157 := (Mathlib.Tactic.Ring.Common.sub_congr q57 (@Mathlib.Tactic.Ring.Common.add_congr ℝ _ _ _ _ _ _ q37 q53 (@Mathlib.Tactic.Ring.Common.add_pf_add_lt ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ _ _)))
     (Mathlib.Tactic.Ring.Common.sub_pf q154 q156) :); have q162 := (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ Real.instCommSemiring (q24 ^ Nat.rawCast 1 * Int.rawCast (Int.negOfNat 1) + 0 :) :);
     have q163 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero q74 q162 :); have q164 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap q161 q163 :); have q165 := (Mathlib.Tactic.Ring.Common.add_congr q157 q158 q164 :);
     have q166 := (Mathlib.Tactic.Ring.Common.sub_congr (@Mathlib.Tactic.Ring.Common.neg_congr ℝ _ _ _ _ q56 (Mathlib.Tactic.Ring.Common.neg_add q68 q40)) q51 (@Mathlib.Tactic.Ring.Common.sub_pf ℝ _ _ _ _ _
     (Mathlib.Tactic.Ring.Common.neg_add q153 q40) (@Mathlib.Tactic.Ring.Common.add_pf_add_lt ℝ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_pf_zero_add ℝ _ _))) :); have q167 := (Mathlib.Tactic.Ring.Common.add_overlap_pf q24 (Nat.rawCast 1)
     (@Mathlib.Meta.NormNum.IsInt.to_raw_eq ℝ _ _ _ (@Mathlib.Meta.NormNum.isInt_add ℝ _ _ _ _ _ _ _ (@Eq.refl (ℝ → ℝ → ℝ) HAdd.hAdd) q76 q76 (@Eq.refl ℤ (Int.negOfNat 2)))) :);
     have q168 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap q167 q80 :); have q169 := (Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero q90 q168 :); have q170 := (Mathlib.Tactic.Ring.Common.add_congr q165 q166 q169 :);
     have q172 := (Mathlib.Tactic.Ring.Common.mul_congr (Mathlib.Tactic.Ring.cast_pos q171) (@Mathlib.Tactic.Ring.Common.sub_congr ℝ _ q24 _ _ _ _ q51 q94 (@Mathlib.Tactic.Ring.Common.sub_pf ℝ _ _ _ _ _ q40
     (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _))) (@Mathlib.Tactic.Ring.Common.add_mul ℝ _ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.mul_add ℝ _ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.mul_pf_right ℝ _ _ _ _ q24 _ q32) q34
     (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) (@Mathlib.Tactic.Ring.Common.zero_mul ℝ _ _) (@Mathlib.Tactic.Ring.Common.add_pf_add_zero ℝ _ _)) :); have q173 := (Mathlib.Tactic.Ring.Common.add_congr q170 q172
     (@Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero ℝ _ _ _ _ _ _ (@Mathlib.Tactic.Ring.Common.add_overlap_pf_zero ℝ _ _ _ q24 _ (Mathlib.Meta.NormNum.IsInt.to_isNat q73)) q80) :); have q174 := (@congrArg _ Prop _ _ (fun _a => _a < 0)
     (Mathlib.Tactic.Ring.of_eq q173 q94) :); have q175 := (@congrArg _ ℝ _ _ (HAdd.hAdd C0) (Eq.trans q103 q109) :); have q176 := (Eq.trans q175 (@congrArg _ ℝ _ _ (HAdd.hAdd C0) q109) :); have q177 := (@congrArg _ ℝ _ _ (HSub.hSub r0)
     (@congrArg _ ℝ _ _ (HAdd.hAdd C0) q109) :); have q178 := (Eq.trans (@congrArg _ ℝ _ _ (HSub.hSub r0) q176) q177 :); have q179 := (Mathlib.Tactic.CancelDenoms.derive_trans q178 (@Mathlib.Tactic.CancelDenoms.sub_subst ℝ _ _ _ _ _ _
     (@rfl ℝ (2 * r0)) (@Mathlib.Tactic.CancelDenoms.add_subst ℝ _ _ _ _ _ _ (@rfl ℝ (2 * C0)) q121)) :); have q185 := (fun (q152 : r0 < C0 + q25) => have q180 := (Eq.mp (@congrArg _ Prop _ _ (fun _a => _a < 0) q179)
     (@Mathlib.Tactic.Linarith.mul_neg ℝ _ _ Real.instIsStrictOrderedRing _ _ (@Mathlib.Tactic.Linarith.sub_neg_of_lt ℝ _ _ Real.instIsOrderedRing _ _ q152) (@Mathlib.Meta.NormNum.isNat_lt_true ℝ _ _ Real.instIsOrderedRing
     (@FloorSemiring.instCharZero ℝ _ _ _) _ _ 0 2 (Mathlib.Meta.NormNum.isNat_ofNat _ q93) (@Mathlib.Meta.NormNum.isNat_ofNat ℝ _ _ 2 (@Eq.refl ℝ 2)) rfl)) :);
     have q181 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ Real.instIsStrictOrderedRing _ _ _ q180 q145 :); have q182 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ Real.instIsStrictOrderedRing _ _ q181 q147 :);
     have q183 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ Real.instIsStrictOrderedRing _ _ _ q182 (@Mathlib.Tactic.Linarith.mul_nonpos ℝ _ _ Real.instIsOrderedRing _ _
     (@Mathlib.Tactic.Linarith.sub_nonpos_of_le ℝ _ _ Real.instIsOrderedRing q24 _ (@tilt_nonpos q21 q20)) (@Mathlib.Meta.NormNum.isNat_lt_true ℝ _ _ Real.instIsOrderedRing (@FloorSemiring.instCharZero ℝ _ _ _) _ _ 0 2
     (Mathlib.Meta.NormNum.isNat_ofNat _ q93) (@Mathlib.Meta.NormNum.isNat_ofNat ℝ _ _ 2 (@Eq.refl ℝ 2)) rfl)) :); (Mathlib.Tactic.Linarith.lt_irrefl (Eq.mp q174 q183) :) :); have q186 := (@_root_.id (C0 + halfV u q20 ≤ r0)
     (le_of_not_gt q185) :); (InCap.mono q22 q151 q186 :)
   have q190 := @Tape.Valid.toRegister _ _ _ qi2
   have q191 := @Blocks.mix_cap _ _ _ _ (blocksV t W) (@instFThOfFlagTheory (Cut t.Reg) qi1) _ _ _ q189
   let q192 := Blocks.add (blocksV t W) (foilV c m l) (halfV u)
   have q193 := @InCap.warp _ (@Tape.fullR (ActDataV.script D) S t) _ (t.act (WorkshopV.testO W J l i β axis)) qi1 q192 _ _ q191
   have q194 := @len_warp _ q187 t.Reg (t.act (WorkshopV.testO W J l i β axis)) qi1 q192
   have q196 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (44 * A) :)
   have q197 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 43) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q198 := HeckeWeil.Money.NormLemma.qp_mul 43 0 1999 0 87999 0 rfl
   have q199 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 44 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 44 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q197 q198)
   have q200 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q199
   have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ q200 (HeckeWeil.Money.NormLemma.rpnat (P u) 87999)
   have q202 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (44 * A)) q201
   have q203 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q202)
   let q204 := P u ^ 88000
   let q205 := q204⁻¹
   have q206 := HeckeWeil.Money.NormLemma.tr _ _ _ q203 (HeckeWeil.Money.NormLemma.ti1' q205)
   have q207 := HeckeWeil.Money.Translate.r_le _ (blurV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q196 q206)
   have q209 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q204) (HeckeWeil.Money.DB.evenNN (P u) 44000)
   have q210 := fun (q195 : ¬0 ≤ blurV u) => have q208 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q207 q195) :); (HeckeWeil.Money.badPair _ _ q208 q209 :)
   have q212 := @WorkshopV.testO_auto _ _ _ _ q190 J s W M l i β axis
   let q214 : ℝ := Nat.cast q21
   let q215 := fluxV u
   let q216 := q215 + q215
   have q222 := @rfl (Blocks (Cut t.Reg) (Fin q21)) (blocksV t W)
   have q233 := @smul_add ℕ ℝ Real.instAddMonoid.toAddZeroClass DistribMulAction.toDistribSMul q21 q216 q215
   have q234 := @congrArg _ (ℝ → ℝ) (Finset.card (α := Fin q21) Finset.univ) _ HSMul.hSMul (Fintype.card_fin q21)
   have q235 := @smul_add ℕ ℝ Real.instAddMonoid.toAddZeroClass DistribMulAction.toDistribSMul q21 q215 q215
   have q236 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring q21 q215
   have q237 := congr (@congrArg _ (ℝ → ℝ) _ _ HAdd.hAdd q236) q236
   have q238 := @congrArg _ (ℝ → ℝ) _ _ HAdd.hAdd (Eq.trans q235 q237)
   have q239 := Eq.trans (Eq.trans (congrFun' q234 (q216 + q215)) q233) (congr q238 q236)
   have q240 := fun (q231 : Fin q21) (q232 : q231 ∈ Finset.univ) => Eq.trans (@Finset.sum_const _ ℝ _ _ _) q239
   have q241 := Eq.trans (Finset.sum_congr rfl q240) (@Finset.sum_const _ ℝ _ _ _)
   let q242 := Nat.cast q21 * q215
   have q243 := @smul_add ℕ ℝ Real.instAddMonoid.toAddZeroClass DistribMulAction.toDistribSMul q21 q242 q242
   have q244 := Eq.trans q243 (@congr ℝ ℝ _ _ _ _ (@congrArg ℝ _ _ _ _ (@nsmul_eq_mul ℝ _ q21 q242)) (@nsmul_eq_mul ℝ _ q21 q242))
   have q245 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring q21 q242
   have q246 := congr (@congrArg _ (ℝ → ℝ) _ _ HAdd.hAdd q244) q245
   have q247 := Eq.trans (@Eq.trans ℝ _ _ _ (@congrFun' ℝ ℝ _ _ q234 _) (@smul_add ℕ ℝ _ _ q21 _ _)) q246
   have q248 := @congrArg _ (ℝ → Prop) _ _ LE.le (Eq.trans q241 q247)
   have q249 := @Distrib.leftDistribClass ℝ instDistribOfSemiring
   have q250 := Eq.trans (@mul_add _ _ _ q249 q214 q216 q215) (@congrFun' ℝ ℝ _ _ (@congrArg ℝ _ _ _ _ (@mul_add ℝ _ _ q249 q214 q215 q215)) _)
   have q251 := Eq.trans (@congrArg _ ℝ _ _ (HMul.hMul q214) q250) (@mul_add ℝ _ _ q249 q214 _ _)
   have q252 := Eq.trans q251 (@congrFun' ℝ ℝ _ _ (@congrArg ℝ _ _ _ _ (@mul_add ℝ _ _ q249 q214 _ _)) _)
   have q253 := @Std.le_refl _ _ (@instReflLe ℝ Real.instPreorder) (Nat.cast q21 * q242 + Nat.cast q21 * q242 + Nat.cast q21 * q242)
   have q254 := of_eq_true (Eq.trans (congr q248 q252) (eq_true q253))
   have q259 := fun (q211 : ℝ) => have q213 := (@cut_warp _ q187 _ _ qi1 (Tape.Auto.bij q212) q192 q211 :); have q217 := (@congrArg _ Prop _ _ (fun _a => gap _a (cut q192 (q211 - blurV u)) ≤ q214 * (q214 * (q216 + q215))) q213 :);
     have q218 := (@Blocks.cut_add _ _ (Fin q21) (Fin.fintype q21) (blocksV t W) q188 (foilV c m l) (halfV u) q211 :); have q219 := (@congrArg _ Prop _ _ (fun _a => gap (Hom.map (t.act (WorkshopV.testO W J l i β axis)) _a) (cut q192
     (q211 - blurV u)) ≤ q214 * (q214 * (q216 + q215))) q218 :); have q220 := (@Blocks.cut_add _ _ (Fin q21) (Fin.fintype q21) (blocksV t W) q188 (foilV c m l) (halfV u) (q211 - blurV u) :); have q221 := (@congrArg _ Prop _ _ (fun _a => gap
     (Hom.map (t.act (WorkshopV.testO W J l i β axis)) (Blocks.glue (blocksV t W) fun i => cut (foilV c m l) (q211 - halfV u i))) _a ≤ q214 * (q214 * (q216 + q215))) q220 :); have q223 := (@congrArg _ Prop _ (Tiles.blocks (Tape.tiles t
     (WorkshopV.coarseProbe W))) (fun _a => gap (Hom.map (t.act (WorkshopV.testO W J l i β axis)) (Blocks.glue _a fun i => cut (foilV c m l) (q211 - halfV u i))) (Blocks.glue _a fun i => cut (foilV c m l)
     (q211 - blurV u - halfV u i)) ≤ q214 * (q214 * (q216 + q215))) q222 :); have q230 := (fun (q224 : Fin q21) (q225 : q224 ∈ Finset.univ) => have q229 := (fun (q226 : Fin q21) (q227 : q226 ∈ Finset.univ) =>
     @gap_cellV qi1 _ _ _ _ qi2 _ hm s c J _ l W i _ axis hβ q224 q226 q211 :); (@Finset.sum_le_sum _ _ _ _ _ _ _ q1 q229 :) :); have q255 := (LE.le.trans (@Finset.sum_le_sum _ _ _ _ _ _ _ q1 q230) q254 :); have q256 := (LE.le.trans
     (@Tiles.gap_glue _ _ q187 _ _ _ _ _ _) q255 :); have q257 := (Eq.mpr (_root_.id q221) (Eq.mpr (_root_.id q223) q256) :); have q258 := (Eq.mpr (_root_.id q217) (Eq.mpr (_root_.id q219) q257) :); (_root_.id q258 :)
   have q260 := @dist_of_leakage _ _ _ _ _ _ qi1 _ q192 q19 q193 q191 (@Tape.rate_cut qi1 _ _ _ q190) q194 (Classical.byContradiction q210) q259
   have q261 := @sub_neg_eq_add ℝ AddGroup.toSubtractionMonoid r0 r0
   have q262 := @congrArg _ Prop _ _ (fun _a => √(_a * (2 * (_a * (q214 * (q214 * (q216 + q215))) + blurV u))) ≤ tolV u) q261
   let q264 := √((r0 + r0) * (2 * ((r0 + r0) * (q214 * (q214 * (q216 + q215))) + blurV u)))
   let q265 := Real.log q204
   let q266 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q265
   let q267 := Real.log q205
   let q268 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q267
   let q269 := P u ^ 320000
   let q270 := q269⁻¹
   let q271 := q270 + q270
   let q272 := q271 + q270
   let q273 := q272 * (q214 * q214)
   let q274 := HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0 * q273
   let q275 := q274 + q205
   let q276 := HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0 * q275
   let q277 := Real.log q276
   let q278 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q277
   let q279 := q266 + (q268 + q278)
   let q280 := P u ^ 40000
   have q281 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 (Real.log q280)
   let q282 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 (Real.log q280⁻¹)
   have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1)) _
     (HeckeWeil.Money.payLeft _ _ _ q282 _ q281)
   let q284 := Real.log (P u)
   let q285 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 q284
   let q286 : ℝ := Nat.cast (Param.r u.base)
   let q287 := Real.log q286
   let q288 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q287
   let q289 := q285 + q288
   let q290 : ℝ := Nat.cast u.base.t
   let q291 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q290
   let q292 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q291
   let q293 := HeckeWeil.Money.scale 657178828175235431025228794967788152579686400000000000000000000000000000000000000000000000000000000339051701032167463574536039899781263678911807488 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292
   let q294 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293
   let q295 := HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1 + q289 + q294
   have q296 := HeckeWeil.Money.payRight _ _ _ q295 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q283)
   let q297 := Real.log q275
   let q298 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q297
   let q299 := √q276
   let q300 := Real.log q299
   let q301 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q300
   let q302 := q298 + q301
   let q303 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0)) + q302
   let q304 := Real.log (q286 ^ 100)
   let q305 := HeckeWeil.Money.scale 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q304
   let q306 := Real.log q284
   let q307 := Real.log q287
   let q308 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 q307
   let q309 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 q306 + q308
   let q310 := q305 + q309
   let q311 := q303 + q310
   let q312 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q290)
   let q313 := HeckeWeil.Money.scale 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q312
   let q314 := Real.log q291
   let q315 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 q314
   let q316 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q315
   let q317 := q313 + q316
   let q318 := Real.log q290
   let q319 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 q318
   let q320 := q319 + HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0)))
   let q321 := q317 + q320
   let q322 := q311 + q321
   have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1) _
     (@HeckeWeil.Money.payLeft 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999994079375157242104862153682155794586503777259356160000 q285 _ q288 q284
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999994079375157242104862153682155794586503777259356160000 q284))
   let q324 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1) + (HeckeWeil.Money.scale 0
     (Real.log q280) + q282) + q279
   have q325 := HeckeWeil.Money.payLeft _ _ _ q324 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q323)
   let q326 := HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1 + (HeckeWeil.Money.scale 1463486403653572143663281511642548723829964799999999999999999999999999999999999999999999999999999987566687830208420210522732527168631657932244647936000 q284 + q288) + q294
   have q327 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 40000 (q295 + q324 + q322) (q326 + q324 + q322) q284
     (HeckeWeil.Money.payLeft _ _ _ q322 _ q325)
   have q328 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (P u) 40000)
   have q329 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q322 _ q296) q327 q328
   have q330 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904
     (Real.log q280⁻¹)
   let q331 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 (Real.log q280)
   have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1)) _
     (HeckeWeil.Money.payRight _ _ _ q331 _ q330)
   have q333 := HeckeWeil.Money.payRight _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q332)
   have q334 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ _ _
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ _ q322 _
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q324 _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q283))))
     (HeckeWeil.Money.payLeft _ _ _ q322 _ q333) (HeckeWeil.Money.flipEq _ _ (Real.log_inv q280))
   have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1) _
     (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 _ _ q288 q284
     (@HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999994079375157242104862153682155794586503777259356160000 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 q284))
   let q336 := q331 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999703968757862105243107684107789729325188862967808 (Real.log q280⁻¹)
   let q337 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1) + q336
   let q338 := q337 + q279
   have q339 := HeckeWeil.Money.payLeft _ _ _ q338 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q335)
   let q340 := HeckeWeil.Money.scale 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999994079375157242104862153682155794586503777259356160000 q284
   let q341 := q340 + q288
   let q342 := HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1 + q341 + q294
   have q343 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 88000 (q342 + q338 + q322) (q326 + q338 + q322) q284
     (HeckeWeil.Money.payLeft _ _ _ q322 _ q339)
   have q344 := HeckeWeil.Money.payRight _ _ _ q342 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q279 _ q337 q265
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q266 _ _ q265
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q265)))
   have q345 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (P u) 88000)
   have q346 := HeckeWeil.Money.payLe _ _ _ _ _ _ q343 (HeckeWeil.Money.payLeft _ _ _ q322 _ q344) q345
   have q347 := HeckeWeil.Money.stepLL _ _ _ q329 (HeckeWeil.Money.stepLL _ _ _ q334 q346)
   have q348 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q267
   have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q265) _
     (HeckeWeil.Money.payLeft _ _ _ q278 _ q348)
   have q350 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q337 _ q349)
   have q351 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q265
   let q352 := HeckeWeil.Money.scale 0 q267
   have q353 := HeckeWeil.Money.payLeft _ _ _ (q352 + q278) _ q351
   have q354 := HeckeWeil.Money.payRight _ _ _ q342 _ (HeckeWeil.Money.payRight _ _ _ q337 _ q353)
   have q355 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q322 _ q354)
   have q356 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q322 _ q350) q355 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q204))
   have q357 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q287
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1) _
     (HeckeWeil.Money.payRight _ _ _ q340 _ q357)
   let q359 := q266 + (q352 + q278)
   let q360 := q337 + q359
   have q361 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q358)
   let q362 := HeckeWeil.Money.scale 0 q287
   let q363 := q340 + q362
   let q364 := HeckeWeil.Money.scale 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 1 + q363 + q294 + q360
   have q365 := HeckeWeil.Money.payScale 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 100 (q364 + q322) (q342 + q360 + q322) q287
     (HeckeWeil.Money.payLeft _ _ _ q322 _ q361)
   have q366 := HeckeWeil.Money.payLeft _ _ _ q321 _
     (@HeckeWeil.Money.payRight 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q310 _ q303 q304
     (@HeckeWeil.Money.payLeft 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q305 _ q309 q304
     (@HeckeWeil.Money.payLeaf 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q304)))
   have q367 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q286 100)
   have q368 := HeckeWeil.Money.payLe _ _ _ _ _ _ q365 (HeckeWeil.Money.payRight _ _ _ q364 _ q366) q367
   have q369 := HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q370 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q369)
   let q371 := HeckeWeil.Money.scale 139379657490816394634598239204052259412377599999999999999999999999999999999999999999999999999999998815875031448420972430736431158917300755451603480034 q304 + q309
   let q372 := q303 + q371
   let q373 := q372 + q321
   have q374 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q370)
   let q375 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 1 + q363
   let q376 := q375 + q294
   let q377 := q376 + q360
   let q378 := q377 + q373
   have q379 := HeckeWeil.Money.payScale 45555636369107320078668860067167074736823861248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q378 (q364 + q373) 1 q374
   have q380 := HeckeWeil.Money.payLeft _ _ _ q360 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 q294 _ q375 _ (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q293 _
     (@HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 45555636369107320078668860067167074736823861248 _)))
   have q381 := HeckeWeil.Money.payScale 45555636369107320078668860067167074736823861248 1 q378 (q375 + (HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293) + q360 + q373)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q373 _ q380)
   have q382 := HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q381 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q383 := HeckeWeil.Money.stepLL _ _ _ q356 (HeckeWeil.Money.stepLL _ _ _ q368 q382)
   have q384 := HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 45555636369107320078668860067167074736823861248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q385 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ (HeckeWeil.Money.payRight _ _ _ q319 _ q384)
   have q386 := HeckeWeil.Money.payRight _ _ _ q372 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q385)
   have q387 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q380) (HeckeWeil.Money.payRight _ _ _ q377 _ q386) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q388 := HeckeWeil.Money.payRight _ _ _ q376 _ (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704 _ q337 q359 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704 _ _ q336 _
     (@HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704 _)))
   let q389 := q319 + HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q390 := q317 + (q389 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0))))
   have q391 := HeckeWeil.Money.payLeft _ _ _ (q372 + q390) _ q388
   have q392 := HeckeWeil.Money.payLe _ _ _ _ _ _ q391 (@HeckeWeil.Money.payZero 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704 _)
     (HeckeWeil.Money.weakenEq _ _ Real.log_one)
   have q393 := HeckeWeil.Money.payLeft _ _ _ q390 _ (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q303 q371 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q302 _
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _)))
   let q394 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 (Real.log 1) + q336 + q359
   let q395 := q376 + q394
   have q396 := HeckeWeil.Money.payLeaf 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q397 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ q396
   have q398 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payRight _ _ _ q389 _ q397)
   let q399 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0)) + q302 + q371
   have q400 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q399 _ q398)
   let q401 := q389 + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0)))
   let q402 := q399 + (q317 + q401)
   let q403 := q395 + q402
   have q404 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 10 (q395 + (q399 + q390)) q403 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q400
   have q405 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log (HeckeWeil.Money.NormLemma.qp 268435455 0))
   have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) _ q405
   have q407 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payRight _ _ _ q389 _ q406)
   have q408 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q399 _ q407)
   have q409 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q395 _ q393) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q404 q408) (@HeckeWeil.Money.weakenEq _ _
     (@HeckeWeil.Money.LogConst.splitLog 25599999999999999999999 24 10 268435455 rfl))
   have q410 := HeckeWeil.Money.stepLL _ _ _ q387 (HeckeWeil.Money.stepLL _ _ _ q392 q409)
   have q411 := HeckeWeil.Money.payLeaf 657178828175235431025228794967788152579686400000000000000000000000000000000000000000000000000000000339051701032167463574536039899781263678911807488 243914400608928690610546918607091453971660799999999999999999999999999999999999999999999999999999997927781305034736701753788754528105276322040774656
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q411)
   have q413 := HeckeWeil.Money.payLeft _ _ _ q394 _ (HeckeWeil.Money.payRight _ _ _ q375 _ q412)
   let q414 := q375 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 901093228784164121635775713574879606551347199999999999999999999999999999999999999999999999999999998266833006066904165328324794427886540000952582144
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292))
   have q415 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 28 q403 (q414 + q394 + q402) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q402 _ q413)
   have q416 := HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log 1)
   have q417 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q416)
   have q418 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payRight _ _ _ q414 _ q417)
   have q419 := HeckeWeil.Money.payLe _ _ _ _ _ _ q408 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q415 q418) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 268435455 1 28 0 rfl))
   have q420 := HeckeWeil.Money.payLeaf 0 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q291
   have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 901093228784164121635775713574879606551347199999999999999999999999999999999999999999999999999999998266833006066904165328324794427886540000952582144 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q420
   have q422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q421
   let q423 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999971547825834633630855589887014599406034039603200 (Real.log 1) + q336
   let q424 := q423 + q359
   have q425 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q375 _ q422)
   have q426 := HeckeWeil.Money.payRight _ _ _ q399 _
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q317 _ q401 q312
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q313 _ q316 q312
     (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q312)))
   let q427 := HeckeWeil.Money.scale 0 q291
   let q428 := q375 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 901093228784164121635775713574879606551347199999999999999999999999999999999999999999999999999999998266833006066904165328324794427886540000952582144
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427))
   let q429 := q428 + q424
   have q430 := HeckeWeil.Money.NormLemma.ticomm q290 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q431 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q432 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431)
   have q433 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q425) (HeckeWeil.Money.payRight _ _ _ q429 _ q426) q432
   have q434 := HeckeWeil.Money.payRight _ _ _ q423 _ (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q266 q277
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q278 q352 q277
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q277)))
   let q435 := HeckeWeil.Money.scale 13937965749081639463459823920405225941237759999999999999999999999999999999999999999999999999999999881587503144842097243073643115891730075545160348003400 q312
   let q436 := q435 + q316
   let q437 := q436 + q401
   have q438 := HeckeWeil.Money.payLeft _ _ _ (q399 + q437) _ (HeckeWeil.Money.payRight _ _ _ q428 _ q434)
   have q439 := HeckeWeil.Money.payLeft _ _ _ q437 _ (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q303 q371 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q302 _
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _)))
   let q440 := q428 + (q423 + (q266 + (q352 + HeckeWeil.Money.scale 0 q277)))
   have q441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0))) _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q298 _ q301 q297
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q297))
   have q442 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q441)
   have q443 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q440 _ q439) (HeckeWeil.Money.payRight _ _ _ q440 _ q442)
   have q448 := fun (q444 : 0 < q299) => have q447 := (fun (q445 : q276 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q445) q444 :); (HeckeWeil.Money.refuteLe _ _ q447 :)
   have q449 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q280) (HeckeWeil.Money.DB.evenNN (P u) 20000)
   have q450 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (160 * A) :)
   have q451 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 159) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q452 := HeckeWeil.Money.NormLemma.qp_mul 159 0 1999 0 319999 0 rfl
   have q453 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 160 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 160 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q451 q452)
   have q454 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q453
   have q455 := HeckeWeil.Money.NormLemma.tr _ _ _ q454 (HeckeWeil.Money.NormLemma.rpnat (P u) 319999)
   have q456 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (160 * A)) q455
   have q457 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q456)
   have q458 := HeckeWeil.Money.NormLemma.tr _ _ _ q457 (HeckeWeil.Money.NormLemma.ti1' q270)
   have q459 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q450 q458) (HeckeWeil.Money.NormLemma.tr _ _ _ q450 q458)
   have q460 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q459 (HeckeWeil.Money.NormLemma.tr _ _ _ q450 q458)
   have q461 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q214) q460
   have q462 := HeckeWeil.Money.NormLemma.tr _ _ _ q461 (HeckeWeil.Money.NormLemma.ticomm q214 q272)
   have q463 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q214) q462
   have q464 := HeckeWeil.Money.NormLemma.tr _ _ _ q463 (@HeckeWeil.Money.NormLemma.tr _ _ q273 (@HeckeWeil.Money.NormLemma.ticomm q214 _) (@HeckeWeil.Money.NormLemma.tiass q272 q214 q214))
   have q465 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13) (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13))
     (@HeckeWeil.Money.NormLemma.qp_add 6399999999999999999999 0 6399999999999999999999 0 12799999999999999999999 0 rfl)) q464
   have q466 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q465 (HeckeWeil.Money.NormLemma.tr _ _ _ q196 q206)
   have q467 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q466
   have q468 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13) (HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13))
     (@HeckeWeil.Money.NormLemma.qp_add 6399999999999999999999 0 6399999999999999999999 0 12799999999999999999999 0 rfl)) q467
   have q469 := HeckeWeil.Money.NormLemma.tr _ _ _ q468 (@HeckeWeil.Money.NormLemma.tr _ _ q276 (@HeckeWeil.Money.NormLemma.tiass' _ _ q275) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q275 q275
     (@HeckeWeil.Money.NormLemma.qp_mul 12799999999999999999999 0 1 0 25599999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q275)))
   have q470 := HeckeWeil.Money.Translate.rdiv 1 (P u ^ (20 * A) :)
   have q471 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q472 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
   have q473 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q471 q472)
   have q474 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q473
   have q475 := HeckeWeil.Money.NormLemma.tr _ _ _ q474 (HeckeWeil.Money.NormLemma.rpnat (P u) 39999)
   have q476 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (20 * A)) q475
   have q477 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q476)
   have q478 := HeckeWeil.Money.NormLemma.tr _ _ _ q477 (HeckeWeil.Money.NormLemma.ti1' (q280⁻¹))
   have q479 := HeckeWeil.Money.Translate.r_le q264 (tolV u) _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q469) (HeckeWeil.Money.NormLemma.tr _ _ _ q470 q478)
   have q483 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q300
   let q484 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q297
   have q485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0))) _ (HeckeWeil.Money.payRight _ _ _ q484 _ q483)
   have q486 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q485)
   let q487 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0)) + (q484 + HeckeWeil.Money.scale 0 q300)
   let q488 := q487 + q371
   let q489 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 25599999999999999999999 0)) + (q484 + q301)
   have q490 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 2 (q440 + (q488 + q437))
     (q440 + (q489 + q371 + q437)) q300 (HeckeWeil.Money.payRight _ _ _ q440 _ q486)
   let q495 := HeckeWeil.Money.scale 0 q318 + HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q496 := q495 + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0)))
   have q497 := HeckeWeil.Money.payLeft _ _ _ q496 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 _ q316 q435 _ (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q315 _
     (@HeckeWeil.Money.payLeaf 0 45555636369107320078668860067167074736823861248 _)))
   have q498 := HeckeWeil.Money.payRight _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q488 _ q497)
   have q499 := HeckeWeil.Money.payLeaf 0 45555636369107320078668860067167074736823861248 q318
   have q500 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q499
   have q501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ q500
   have q502 := HeckeWeil.Money.payRight _ _ _ q488 _ (HeckeWeil.Money.payRight _ _ _ q436 _ q501)
   have q503 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q498 (HeckeWeil.Money.payRight _ _ _ q429 _ q502)
   have q504 := HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 45555636369107320078668860067167074736823861248 q314
   have q505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q504
   have q506 := HeckeWeil.Money.payLeft _ _ _ q496 _ (HeckeWeil.Money.payRight _ _ _ q435 _ q505)
   have q507 := HeckeWeil.Money.payRight _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q488 _ q506)
   have q516 := fun (q508 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q509 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q511 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q508 :); have q512 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q509 :); have q515 := (fun (q510 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q513 := (HeckeWeil.Money.stepTL _ _ _ q512 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q510) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q511 q513) :) :);
     (HeckeWeil.Money.refuteLe _ _ q515 :)
   have q517 := HeckeWeil.Money.protectCut _ q516 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q518 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q519 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q518
   have q520 := HeckeWeil.Money.NormLemma.tr _ _ _ q519 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q521 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q520
   have q522 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q521) (HeckeWeil.Money.NormLemma.rr q290)
   have q523 := HeckeWeil.Money.Translate.yes _ _ q522 (Param.t_big u.base)
   have q524 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q523
   have q525 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q517 q524)
   have q526 := HeckeWeil.Money.payLe _ _ _ _ _ _ q503 q507 (HeckeWeil.Money.flipEq _ _ q525)
   let q527 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496 q314
   let q528 := q435 + q527
   have q529 := HeckeWeil.Money.payRight _ _ _ q528 _
     (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 _ _ q495 _ q397)
   have q530 := HeckeWeil.Money.payRight _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q488 _ q529)
   let q531 := q488 + (q528 + (q495 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0)))))
   let q532 := q429 + q531
   have q533 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999819316868812320094670217350945879715081093120 4096 q532 (q429 + (q488 + (q528 + q496))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q530
   have q534 := HeckeWeil.Money.payLeaf 901093228784164121635775713574879606551347199999999999999999999999999999999999999999999999999999998266833006066904165328324794427886540000952582144 404553198973130715750019486410443432394751999999999999999999999999999999999999999999999999999999996563045478547952840816874449692523940272553328640
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q534)
   have q536 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payRight _ _ _ q375 _ q535)
   let q537 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1305646427757294837385795199985323038946099199999999999999999999999999999999999999999999999999999994829878484614857006145199244120410480273505910784
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427)
   let q538 := q375 + q537 + q424
   have q539 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999819316868812320094670217350945879715081093120 19022 q532 (q538 + q531) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q531 _ q536)
   have q540 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q318) _ q384
   have q542 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 268435455 0))) _ q541
   have q543 := HeckeWeil.Money.payRight _ _ _ q488 _ (HeckeWeil.Money.payRight _ _ _ q528 _ q542)
   have q544 := HeckeWeil.Money.payRight _ _ _ q488 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 _ q320 q528 q318 (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ _ q318
     (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ q319 _ q318 q499)))
   have q545 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q538 _ q543) (HeckeWeil.Money.payRight _ _ _ q538 _ q544) (@HeckeWeil.Money.DB.logPosLe _ q290 (@Real.exp_pos _) q523)
   have q546 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q533 q539 q540) q545
   have q547 := HeckeWeil.Money.payRight _ _ _ q488 _
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 _ q528 q320 q312
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q313 q435 q527 q312
     (@HeckeWeil.Money.payLeaf 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q312)))
   let q548 := q313 + q527 + q320
   have q549 := HeckeWeil.Money.payLeft _ _ _ (q488 + q548) _
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 _ _ q424 q287
     (@HeckeWeil.Money.payLeft 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q375 _ q537 q287
     (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q363 q341 _ q287
     (HeckeWeil.Money.payRight _ _ _ q340 _ q357))))
   have q550 := HeckeWeil.Money.DB.rpPos _ q290 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q551 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q290 q290
     (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q290)))
   have q552 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q286) q551
   have q553 := HeckeWeil.Money.Translate.yes _ _ q552 (Param.r_eq u.base)
   have q554 := HeckeWeil.Money.DB.logPosLe _ _ q550 (HeckeWeil.Money.flipEq _ _ q553)
   have q555 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q538 _ q547) q549 q554
   have q556 := HeckeWeil.Money.payRight _ _ _ q487 _
     (@HeckeWeil.Money.payLeft 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q305 _ q309 q304
     (@HeckeWeil.Money.payLeaf 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q304))
   have q557 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 1 + q341 + q537 + q424) _ (HeckeWeil.Money.payLeft _ _ _ q548 _ q556)
   have q558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 1) _
     (@HeckeWeil.Money.payLeft 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q340 _ q288 q284
     (@HeckeWeil.Money.payLeaf 696898287454081973172991196020261297061887999999999999999999999999999999999999999999999999999999994079375157242104862153682155794586503777259356160000 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999407937515724210486215368215579458650377725801740017 q284))
   have q559 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q537 _ q558)
   let q560 := q487 + q310 + q548
   have q561 := HeckeWeil.Money.stepTL _ _ _ q550 (HeckeWeil.Money.flipEq _ _ q553)
   have q562 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q286 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q286 q286 _ _ (HeckeWeil.Money.NormLemma.rr q286) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q286 99))
   have q563 := HeckeWeil.Money.Translate.r_le _ _ _ _ q562 (HeckeWeil.Money.NormLemma.rr (P u))
   have q564 := HeckeWeil.Money.Translate.yes _ _ q563 (@And.left _ _ (@P_bounds u))
   have q565 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q561) q564
   have q566 := HeckeWeil.Money.payLe _ _ _ _ _ _ q557 (HeckeWeil.Money.payLeft _ _ _ q560 _ q559) q565
   let q567 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985157900017 q284 + q288
   let q568 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248 1 + q567
   let q569 := q568 + q537
   have q570 := HeckeWeil.Money.payRight _ _ _ q569 _ (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q423 q359 _
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q336 _ _ (HeckeWeil.Money.payRight _ _ _ q331 _ q330)))
   have q571 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q561) q564
   have q572 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q280) (HeckeWeil.Money.DB.evenPos _ 40000 q571)
   let q576 := q331 + q282
   let q577 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999971547825834633630855589887014599406034039603200 (Real.log 1) + q576
   let q578 := q577 + q359
   have q579 := HeckeWeil.Money.payLeft _ _ _ q578 _
     (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q537 _ q568 q291
     (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 _ _ _ q291
     (@HeckeWeil.Money.payRight 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 q427 q292 _ q291 q420)))
   let q580 := q489 + q310
   have q581 := HeckeWeil.Money.payLeft _ _ _ (q580 + q548) _ q579
   have q582 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 6968982874540819731729911960202612970618879999999999999999999999999999999999999999999999999999999940793751572421048621536821557945865037772580174001700 _) q581
     (HeckeWeil.Money.DB.mulPP _ _ q517 q524)
   let q583 := q568 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1305646427757294837385795199985323038946099199999999999999999999999999999999999999999999999999999994829878484614857006145199244120410480273505910784
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292)) + q578
   have q584 := HeckeWeil.Money.payRight _ _ _ q583 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 _ q548 q580 q314 (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q320 q314
     (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 _ q527 q313 q314 q505)))
   have q585 := HeckeWeil.Money.payRight _ _ _ q489 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 q309 _ q305 q307 (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 q308 _ _ q307
     (@HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 45555636369107320078668860067167074736823861248 q307)))
   let q586 := q313 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q315) + q320
   have q587 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payLeft _ _ _ q586 _ q585)
   have q591 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q312) _ (HeckeWeil.Money.payLeaf 0 1 q291)
   have q592 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q287) _ q591
   have q593 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q287) _ (@HeckeWeil.Money.payRight 1 _ _ q427 q312 (@HeckeWeil.Money.payLeaf 1 1 q312))
   have q598 := fun (q588 : q312 = q291) (q589 : q312 ≤ q287) => have q594 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q592 q593 (HeckeWeil.Money.flipEq _ _ q588) :); have q597 := (fun (q590 : q287 < q291) =>
     have q595 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q312 q287 q593 (@HeckeWeil.Money.payLeft 1 _ _ _ q287 (@HeckeWeil.Money.payLeaf 1 1 q287)) q589) (@HeckeWeil.Money.payLt 0 _ _ _ q287 q291
     (@HeckeWeil.Money.payLeft 1 _ _ _ q287 (@HeckeWeil.Money.payLeaf 1 1 q287)) q592 q590) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q594 q595) :) :); (HeckeWeil.Money.refuteLt _ _ q597 :)
   have q599 := HeckeWeil.Money.protectCut _ q598 (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431) q554
   have q600 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q291) _ _ _ (HeckeWeil.Money.Bridge.right q287) (HeckeWeil.Money.DB.mulPP _ _ q517 q524) q599
   have q601 := HeckeWeil.Money.payLeaf 1305646427757294837385795199985323038946099199999999999999999999999999999999999999999999999999999994556544666400213085673186083717408031852562743296 273333818214643920472013160403002448420943167488
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q602 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q601)
   have q603 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q602)
   let q604 := q580 + q586
   let q605 := q568 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1305646427757294837385795199985323038946099199999999999999999999999999999999999999999999999999999994556544666400213085673186083717408031852562743296
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292)) + q578
   have q606 := HeckeWeil.Money.payScale 45555636369107320078668860067167074736823861248 6 (q605 + q604) (q583 + q604) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q604 _ q603)
   have q607 := HeckeWeil.Money.payRight _ _ _ q489 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 q309 _ q305 q306 (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q308 q306
     (@HeckeWeil.Money.payLeaf 45555636369107320078668860067167074736823861248 45555636369107320078668860067167074736823861248 q306)))
   have q608 := HeckeWeil.Money.payRight _ _ _ q605 _ (HeckeWeil.Money.payLeft _ _ _ q586 _ q607)
   let q610 := HeckeWeil.Money.NormLemma.qp 99 0 * q287
   have q614 := fun (q609 : 0 < q610) => have q613 := (fun (q611 : q287 ≤ 0) => have q612 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q287) q611 :); (HeckeWeil.Money.absurdLe _ _ q612 q609 :) :);
     (HeckeWeil.Money.refuteLe _ _ q613 :)
   let q616 := HeckeWeil.Money.scale 1 q610
   let q617 := HeckeWeil.Money.scale 100 q287
   let q622 := HeckeWeil.Money.scale 100 q291 + HeckeWeil.Money.scale 100 q312
   let q623 := q362 + q616 + q622
   have q624 := HeckeWeil.Money.payScale 1 100 q623 (q617 + q616 + q622) q287 (@HeckeWeil.Money.payLeft 100 _ _ _ q287 (@HeckeWeil.Money.payLeft 100 q362 q617 q616 q287 (@HeckeWeil.Money.payLeaf 0 100 q287)))
   have q625 := HeckeWeil.Money.payScale 1 1 q623 (q362 + HeckeWeil.Money.scale 2 q610 + q622) q610 (@HeckeWeil.Money.payLeft 1 _ _ q622 q610 (@HeckeWeil.Money.payRight 1 q616 _ q362 q610 (@HeckeWeil.Money.payLeaf 1 1 q610)))
   have q627 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q312) _ (HeckeWeil.Money.payLeaf 0 100 q291)
   have q628 := HeckeWeil.Money.payRight _ _ _ (q362 + HeckeWeil.Money.scale 2 q610) _ q627
   have q629 := HeckeWeil.Money.payRight _ _ _ (q362 + HeckeWeil.Money.scale 2 q610) _ (@HeckeWeil.Money.payRight 100 _ _ q427 q312 (@HeckeWeil.Money.payLeaf 100 100 q312))
   have q636 := fun (q615 : q616 = q617) (q618 : q312 = q291) (q619 : q312 ≤ q287) (q620 : 0 < q291) => have q626 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q624 q625 (HeckeWeil.Money.flipEq _ _ q615) :);
     have q630 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q628 q629 (HeckeWeil.Money.flipEq _ _ q618) :); have q631 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q629 (@HeckeWeil.Money.payLeft 100 _ _ _ q287
     (@HeckeWeil.Money.payLeft 100 q362 q617 _ q287 (@HeckeWeil.Money.payLeaf 0 100 q287))) q619 :); have q635 := (fun (q621 : q610 ≤ 0) => have q632 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q622 q610
     (@HeckeWeil.Money.payRight 1 q616 _ q617 q610 (@HeckeWeil.Money.payLeaf 1 1 q610))) (@HeckeWeil.Money.payZero 1 _) q621 :); have q633 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q291
     (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q622 _ q291 q627) q620) q632 :); have q634 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q626 q630) (HeckeWeil.Money.stepLT _ _ _ q631 q633) :);
     (HeckeWeil.Money.crash _ q634 :) :); (HeckeWeil.Money.refuteLe _ _ q635 :)
   have q637 := HeckeWeil.Money.protectCut _ q636 (HeckeWeil.Money.DB.mulScale 99 0 q287) (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431) q554 (HeckeWeil.Money.DB.mulPP _ _ q517 q524)
   let q644 := HeckeWeil.Money.scale 1 q284
   let q645 := q644 + q362
   let q646 := HeckeWeil.Money.scale 1 q304
   let q647 := HeckeWeil.Money.scale 36 q291 + (q646 + HeckeWeil.Money.scale 36 q312)
   let q648 := q644 + q617
   let q649 := q648 + q647
   have q650 := HeckeWeil.Money.payScale 1 100 (q645 + q647) q649 q287 (@HeckeWeil.Money.payLeft 100 _ _ _ q287 (@HeckeWeil.Money.payRight 100 q362 q617 _ q287 (@HeckeWeil.Money.payLeaf 0 100 q287)))
   have q651 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q312) _ (HeckeWeil.Money.payLeaf 1 1 q304)
   have q652 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q291) _ q651
   have q654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q304) _ (HeckeWeil.Money.payLeaf 36 36 q312)
   have q655 := HeckeWeil.Money.payRight _ _ _ q645 _ (HeckeWeil.Money.payRight _ _ _ q427 _ q654)
   let q659 := q644 + HeckeWeil.Money.scale 36 q287
   have q660 := HeckeWeil.Money.payRight _ _ _ q659 _ (@HeckeWeil.Money.payRight 1 _ _ q427 q304 q651)
   have q661 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q287) _ (HeckeWeil.Money.payLeaf 1 1 q284)
   have q662 := HeckeWeil.Money.payLeft _ _ _ (q427 + (q646 + HeckeWeil.Money.scale 36 q312)) _ q661
   have q663 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 2 q284 + HeckeWeil.Money.scale 36 q287 + (q427 + (q646 + HeckeWeil.Money.scale 36 q312)))
   have q664 := HeckeWeil.Money.payLeft _ _ _ (q646 + HeckeWeil.Money.scale 36 q312) _ (HeckeWeil.Money.payLeaf 0 36 q291)
   have q665 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q284 + HeckeWeil.Money.scale 36 q287) _ q664
   have q666 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payLeaf 36 64 q287)
   have q667 := HeckeWeil.Money.payScale 1 64 (q659 + q647) q649 q287 (HeckeWeil.Money.payLeft _ _ _ q647 _ q666)
   have q673 := fun (q638 : q304 = q617) (q639 : q312 = q291) (q640 : q312 ≤ q287) (q641 : q304 ≤ q284) (q642 : 0 < q291) => have q653 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q650 (HeckeWeil.Money.payRight _ _ _ q645 _ q652)
     (HeckeWeil.Money.flipEq _ _ q638) :); have q656 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ q645 q291 (@HeckeWeil.Money.payLeft 36 q427 _ _ q291 (@HeckeWeil.Money.payLeaf 0 36 q291))) q655
     (HeckeWeil.Money.flipEq _ _ q639) :); have q657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q655 (@HeckeWeil.Money.payLeft 36 q645 _ _ q287 (@HeckeWeil.Money.payRight 36 q362 _ q644 q287 (@HeckeWeil.Money.payLeaf 0 36 q287))) q640 :);
     have q658 := (HeckeWeil.Money.stepLL _ _ _ q653 (HeckeWeil.Money.stepLL _ _ _ q656 q657) :); have q672 := (fun (q643 : q284 ≤ HeckeWeil.Money.scale 64 q287) => have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1 q659 _ q647 q284 q661) q667 q643 :); have q669 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q663 q665 q642) q668 :); have q670 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q660 q662 q641) q669 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q658 q670) :) :); (HeckeWeil.Money.refuteLe _ _ q672 :)
   have q674 := HeckeWeil.Money.protectCut _ q673 (HeckeWeil.Money.DB.powLog q286 100) (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431) q554 q565 (HeckeWeil.Money.DB.mulPP _ _ q517 q524)
   have q675 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q287) _ (@HeckeWeil.Money.Bridge.dyadic _ q287 q307 (HeckeWeil.Money.Bridge.right q287) 6) _ _ _ (HeckeWeil.Money.Bridge.right q284)
     (HeckeWeil.Money.protectCut _ q614 q637) q674
   have q676 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q606 q587) q608 q675
   have q677 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q587 q600) q676
   let q678 := HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1305646427757294837385795199985323038946099200000000000000000000000000000000000000000000000000000000387666121645950055742800172314793598166016983040
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292)
   have q679 := HeckeWeil.Money.payLeaf 0 45555636369107320078668860067167074736823861248 1
   have q680 := HeckeWeil.Money.payLeft _ _ _ q678 _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q679)
   let q681 := q489 + (q305 + (HeckeWeil.Money.scale 91111272738214640157337720134334149473647722496 q306 + q308)) + q586
   have q682 := HeckeWeil.Money.payLeft _ _ _ q681 _ (HeckeWeil.Money.payLeft _ _ _ q578 _ q680)
   have q683 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 q604 _ _ q306 (HeckeWeil.Money.payLeft _ _ _ q586 _ q607)) q682
   have q684 := HeckeWeil.Money.payLeaf 1305646427757294837385795199985323038946099199999999999999999999999999999999999999999999999999999994556544666400213085673186083717408031852562743296 5831121455245736970069614088597385566313454239744
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q684)
   have q686 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q568 _ q685)
   let q687 := q605 + q681
   have q688 := HeckeWeil.Money.payScale 45555636369107320078668860067167074736823861248 128 q687 (q568 + q678 + q578 + q681) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q681 _ q686)
   have q689 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q683 (HeckeWeil.Money.payNeg _ _ _ _ q688)
   let q690 := q306 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q691 := HeckeWeil.Money.payScale 133875983 340282366920938463463374607431768211456 (HeckeWeil.Money.scale 0 1 + q567 + q678 + q578 + q604) q687 q690 q689
   have q692 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (@HeckeWeil.Money.payLeft 133875983 _ q285 q288 q284
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985157900017 133875983 q284))
   have q693 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payLeft _ _ _ q678 _ q692)
   let q700 := HeckeWeil.Money.scale 68 q291 + (q646 + HeckeWeil.Money.scale 68 q312)
   let q701 := q648 + q700
   have q702 := HeckeWeil.Money.payScale 1 100 (q645 + q700) q701 q287 (@HeckeWeil.Money.payLeft 100 q645 q648 _ q287 (@HeckeWeil.Money.payRight 100 q362 q617 q644 q287 (@HeckeWeil.Money.payLeaf 0 100 q287)))
   have q704 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q304) _ (HeckeWeil.Money.payLeaf 68 68 q312)
   have q705 := HeckeWeil.Money.payRight _ _ _ q645 _ (HeckeWeil.Money.payRight _ _ _ q427 _ q704)
   let q709 := q644 + HeckeWeil.Money.scale 68 q287
   have q710 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q312) _ (HeckeWeil.Money.payLeaf 1 1 q304)
   have q711 := HeckeWeil.Money.payRight _ _ _ q709 _ (HeckeWeil.Money.payRight _ _ _ q427 _ q710)
   have q712 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q287) _ (HeckeWeil.Money.payLeaf 1 1 q284)
   have q713 := HeckeWeil.Money.payLeft _ _ _ (q427 + (q646 + HeckeWeil.Money.scale 68 q312)) _ q712
   have q714 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 2 q284 + HeckeWeil.Money.scale 68 q287 + (q427 + (q646 + HeckeWeil.Money.scale 68 q312)))
   have q715 := HeckeWeil.Money.payLeft _ _ _ (q646 + HeckeWeil.Money.scale 68 q312) _ (HeckeWeil.Money.payLeaf 0 68 q291)
   have q716 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q284 + HeckeWeil.Money.scale 68 q287) _ q715
   have q717 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payLeaf 68 32 q287)
   have q718 := HeckeWeil.Money.payScale 1 32 (q709 + q700) q701 q287 (HeckeWeil.Money.payLeft _ _ _ q700 _ q717)
   have q724 := fun (q694 : q304 = q617) (q695 : q312 = q291) (q696 : q312 ≤ q287) (q697 : q304 ≤ q284) (q698 : 0 < q291) => have q703 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q702 (@HeckeWeil.Money.payRight 1 q700 _ q645 q304
     (@HeckeWeil.Money.payRight 1 _ _ _ q304 (@HeckeWeil.Money.payLeft 1 q646 _ _ q304 (HeckeWeil.Money.payLeaf 1 1 q304)))) (HeckeWeil.Money.flipEq _ _ q694) :); have q706 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 68 _ _ q645 q291 (@HeckeWeil.Money.payLeft 68 q427 _ _ q291 (@HeckeWeil.Money.payLeaf 0 68 q291))) q705 (HeckeWeil.Money.flipEq _ _ q695) :); have q707 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q705
     (@HeckeWeil.Money.payLeft 68 q645 _ _ q287 (@HeckeWeil.Money.payRight 68 q362 _ q644 q287 (@HeckeWeil.Money.payLeaf 0 68 q287))) q696 :); have q708 := (HeckeWeil.Money.stepLL _ _ _ q703 (HeckeWeil.Money.stepLL _ _ _ q706 q707) :);
     have q723 := (fun (q699 : q284 < HeckeWeil.Money.scale 32 q287) => have q719 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q709 _ q700 q284 q712) q718 q699 :); have q720 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q714 q716 q698) q719 :); have q721 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q711 q713 q697) q720 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q708 q721) :) :);
     (HeckeWeil.Money.refuteLt _ _ q723 :)
   have q725 := HeckeWeil.Money.protectCut _ q724 (HeckeWeil.Money.DB.powLog q286 100) (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431) q554 q565 (HeckeWeil.Money.DB.mulPP _ _ q517 q524)
   have q726 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q287) _ (@HeckeWeil.Money.Bridge.dyadic _ q287 q307 (HeckeWeil.Money.Bridge.right q287) 5) _ _ _ (HeckeWeil.Money.Bridge.right q284)
     (HeckeWeil.Money.protectCut _ q614 q637) q725
   have q727 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q284) 128 q726
   have q728 := HeckeWeil.Money.payLe _ _ _ _ _ _ q691 (HeckeWeil.Money.payLeft _ _ _ q604 _ q693) q727
   let q729 := HeckeWeil.Money.scale 0 1 + q289
   have q730 := HeckeWeil.Money.payLeaf 1305646427757294837385795199985323038946099200000000000000000000000000000000000000000000000000000000387666121645950055742800172314793598166016983040 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q730)
   have q732 := HeckeWeil.Money.payLeft _ _ _ q578 _ (HeckeWeil.Money.payRight _ _ _ q729 _ q731)
   let q733 := q311 + q586
   let q734 := q729 + q678 + q578
   let q735 := q729 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1314357656350470862050457589935576305159372800000000000000000000000000000000000000000000000000000000313658311111476366519721199262225929463232724992
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292))
   have q736 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 1 (q734 + q733) (q735 + q578 + q733) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q733 _ q732)
   have q737 := HeckeWeil.Money.payLeft _ _ _ q733 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q578 _ q735 q267
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q359 q279 q577 q267
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q266 q267 (HeckeWeil.Money.payLeft _ _ _ q278 _ q348))))
   have q738 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q205) 1
   have q741 := HeckeWeil.Money.DB.scaleSame 25599999999999999999999 0 q275
   have q744 := fun (q739 : 0 < q276) => have q743 := (fun (q740 : q275 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q741 q740) q739 :); (HeckeWeil.Money.refuteLe _ _ q743 :)
   let q747 := HeckeWeil.Money.scale 2 q274
   let q749 := HeckeWeil.Money.scale 2 q205
   have q750 := HeckeWeil.Money.payLeft _ _ _ (q749 + HeckeWeil.Money.scale 0 q275) _ (HeckeWeil.Money.payLeaf 2 2 q274)
   have q751 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q275) _ (HeckeWeil.Money.payLeaf 2 2 q205)
   have q752 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q274) _ q751
   have q754 := HeckeWeil.Money.payScale 1 2 (q747 + (HeckeWeil.Money.scale 4 q205 + HeckeWeil.Money.scale 0 q275)) (HeckeWeil.Money.scale 4 q274 + (HeckeWeil.Money.scale 4 q205 + HeckeWeil.Money.scale 0 q275)) q274
     (@HeckeWeil.Money.payLeft 2 q747 _ _ q274 (HeckeWeil.Money.payLeaf 2 2 q274))
   have q755 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q205) _ (HeckeWeil.Money.payLeaf 0 1 q275)
   have q760 := fun (q745 : q275 = q275) (q746 : q747 ≤ q275) => have q753 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q747 q275 (@HeckeWeil.Money.payRight 2 _ _ q749 q275 (@HeckeWeil.Money.payLeaf 0 2 q275)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q750 q752) (HeckeWeil.Money.weakenEq _ _ q745) :); have q756 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q754 (HeckeWeil.Money.payRight _ _ _ q747 _ q755) q746 :); have q759 := (fun
     (q748 : q749 < q275) => have q757 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q205 (@HeckeWeil.Money.payRight 2 _ _ q747 q205 (@HeckeWeil.Money.payLeft 2 q749 _ _ q205 (HeckeWeil.Money.payLeaf 2 2 q205))))
     (@HeckeWeil.Money.payRight 1 _ _ q747 q275 (@HeckeWeil.Money.payRight 1 _ _ q749 q275 (@HeckeWeil.Money.payLeaf 1 1 q275))) q748 :); have q758 := (HeckeWeil.Money.stepLT _ _ _ q753 (HeckeWeil.Money.stepLT _ _ _ q756 q757) :);
     (HeckeWeil.Money.crash _ q758 :) :); (HeckeWeil.Money.refuteLt _ _ q759 :)
   let q762 := Real.log q274
   let q763 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q762
   have q768 := fun (q761 : q763 ≤ q297) (q764 : 0 < q275) => have q767 := (fun (q765 : q275 < q747) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q275 q297 (HeckeWeil.Money.Bridge.right q275) _ q747 q763
     (@HeckeWeil.Money.Bridge.dyadic _ q274 q762 (@HeckeWeil.Money.Bridge.right q274) 1) q764 q765) q761 :); (HeckeWeil.Money.refuteLt _ _ q767 :)
   let q770 := Real.log q269
   let q771 := Real.log q270
   let q772 := Real.log (P u ^ 90000)
   let q773 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * P u ^ 90000)
   let q774 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q772
   let q775 := Real.log (q214 * q214)
   let q776 := Real.log q214
   let q777 := q776 + q776
   let q778 := Real.log q273
   let q779 := Real.log q272
   let q780 := q779 + q775
   let q781 := Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) + q778
   let q782 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q771
   let q815 := HeckeWeil.Money.scale 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q291
   let q816 := q815 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1)
   let q817 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q816
   have q818 := HeckeWeil.Money.payLeaf 0 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999976317500628968419448614728623178346015109037424640000 q284
   let q819 := HeckeWeil.Money.scale 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q287
   have q820 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1) _
     (HeckeWeil.Money.payLeft _ _ _ q819 _ q818)
   let q821 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q770
   let q822 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q775
   let q823 := q822 + HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q776
   let q824 := q821 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q771 + q823
   let q825 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q778
   let q826 := q825 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q779
   let q827 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q762
   let q828 := q826 + (q827 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)))
   let q829 := q824 + q828
   have q830 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payLeft _ _ _ q817 _ q820)
   let q831 := q268 + q298
   let q832 := q266 + q831
   let q833 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q772
   let q834 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q773
   let q835 := q833 + q834
   let q836 := HeckeWeil.Money.scale 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q304
   let q837 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 q306
   let q838 := q836 + q837
   let q839 := q835 + q838
   let q840 := q832 + q839
   let q841 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 q307
   let q842 := q841 + HeckeWeil.Money.scale 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q312
   let q843 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 q314
   let q844 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q843
   let q845 := q842 + q844
   let q846 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 q318
   let q847 := q846 + HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0)))
   let q848 := q845 + q847
   let q849 := q840 + q848
   let q850 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + (HeckeWeil.Money.scale 0 q284 + q819) + q817
   let q851 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + (HeckeWeil.Money.scale 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999976317500628968419448614728623178346015109037424640000 q284 + q819)
   let q852 := q851 + q817 + q829
   have q853 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 320000 (q850 + q829 + q849) (q852 + q849) q284
     (HeckeWeil.Money.payLeft _ _ _ q849 _ q830)
   have q854 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q770
   have q855 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q771) _ q854
   have q856 := HeckeWeil.Money.payLeft _ _ _ q828 _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q855)
   have q857 := HeckeWeil.Money.payLeft _ _ _ q849 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q856)
   have q859 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q771
   have q860 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q770) _ q859
   have q861 := HeckeWeil.Money.payLeft _ _ _ q828 _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q860)
   have q862 := HeckeWeil.Money.payLeft _ _ _ q849 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q861)
   have q863 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q771) _ q854
   have q864 := HeckeWeil.Money.payLeft _ _ _ q828 _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q863)
   have q865 := HeckeWeil.Money.payLeft _ _ _ q849 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q864)
   have q867 := HeckeWeil.Money.payLeft _ _ _ q848 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q832 q839 q265
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q266 q831 q265
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q265)))
   let q868 := q821 + HeckeWeil.Money.scale 0 q771
   let q869 := q868 + q823
   let q870 := q869 + q828
   let q871 := q850 + q870
   have q872 := HeckeWeil.Money.payLeaf 0 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 q284
   have q873 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1) _
     (HeckeWeil.Money.payLeft _ _ _ q819 _ q872)
   have q874 := HeckeWeil.Money.payLeft _ _ _ q870 _ (HeckeWeil.Money.payLeft _ _ _ q817 _ q873)
   let q875 := HeckeWeil.Money.scale 0 q265 + q831 + q839 + q848
   let q876 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + (q285 + q819) + q817 + q870
   have q877 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 88000 (q871 + q875) (q876 + q875) q284
     (HeckeWeil.Money.payLeft _ _ _ q875 _ q874)
   have q880 := HeckeWeil.Money.payLeft _ _ _ q839 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q831 _ q266 q267
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q268 _ q298 q267
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q267)))
   have q881 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q880)
   let q883 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q267
   let q884 := q266 + (q883 + q298)
   have q885 := HeckeWeil.Money.payRight _ _ _ q884 _
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q835 q838 q772
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q833 q834 q772
     (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q772)))
   have q886 := HeckeWeil.Money.payRight _ _ _ q876 _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q885)
   have q887 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1) _
     (@HeckeWeil.Money.payLeft 1568021146771684439639230191045587918389247999999999999999999999999999999999999999999999999999999986678594103794735939845784850537819633498833551360000 q285 _ q819 q284
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076799999999999999999999999999999999999999999999999999999993487312672966315348369050371374045154154985291776000 1568021146771684439639230191045587918389247999999999999999999999999999999999999999999999999999999986678594103794735939845784850537819633498833551360000 q284))
   have q888 := HeckeWeil.Money.payLeft _ _ _ q870 _ (HeckeWeil.Money.payLeft _ _ _ q817 _ q887)
   let q889 := HeckeWeil.Money.scale 0 q772
   let q890 := q889 + q834
   let q891 := q884 + (q890 + q838) + q848
   let q892 := HeckeWeil.Money.scale 2334609262971174610129520506667875345157324799999999999999999999999999999999999999999999999999999980165906776761051288214835221911864787653818843136000 q284
   let q893 := q892 + q819
   let q894 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + q893 + q817 + q870 + q891
   have q895 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 90000 (q876 + q891) q894 q284
     (HeckeWeil.Money.payLeft _ _ _ q891 _ q888)
   have q897 := HeckeWeil.Money.payLeaf 0 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q287
   have q898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1) _
     (HeckeWeil.Money.payRight _ _ _ q892 _ q897)
   have q899 := HeckeWeil.Money.payLeft _ _ _ q870 _ (HeckeWeil.Money.payLeft _ _ _ q817 _ q898)
   let q900 := q892 + q362
   let q901 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + q900 + q817 + q870
   have q902 := HeckeWeil.Money.payScale 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 100 (q901 + q891) q894 q287
     (HeckeWeil.Money.payLeft _ _ _ q891 _ q899)
   have q903 := HeckeWeil.Money.payRight _ _ _ q884 _
     (@HeckeWeil.Money.payRight 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q838 _ q890 q304
     (@HeckeWeil.Money.payLeft 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q836 _ q837 q304
     (@HeckeWeil.Money.payLeaf 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q304)))
   have q904 := HeckeWeil.Money.payRight _ _ _ q901 _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q903)
   have q906 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q907 := HeckeWeil.Money.payLeft _ _ _ q817 _ (HeckeWeil.Money.payLeft _ _ _ q900 _ q906)
   let q908 := HeckeWeil.Money.scale 905967773690306565124888554826339686180454399999999999999999999999999999999999999999999999999999992303187704414736320799786802532962454910436884608482 q304 + q837
   let q909 := q884 + (q890 + q908)
   let q910 := q909 + q848
   have q911 := HeckeWeil.Money.payLeft _ _ _ q910 _ (HeckeWeil.Money.payLeft _ _ _ q870 _ q907)
   let q912 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 1 + q900
   let q913 := q912 + q817 + q870
   let q914 := q913 + q910
   have q915 := HeckeWeil.Money.payScale 47367223467344206167932050681221743978536239104 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q914 (q901 + q910) 1 q911
   have q916 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q917 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q916
   have q918 := HeckeWeil.Money.payRight _ _ _ q912 _ (HeckeWeil.Money.payLeft _ _ _ q816 _ q917)
   have q919 := HeckeWeil.Money.payLeft _ _ _ q910 _ (HeckeWeil.Money.payLeft _ _ _ q870 _ q918)
   have q920 := HeckeWeil.Money.payScale 47367223467344206167932050681221743978536239104 1 q914 (q912 + (HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q816) + q870 + q910) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q919
   have q923 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q924 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ (HeckeWeil.Money.payRight _ _ _ q846 _ q923)
   have q925 := HeckeWeil.Money.payRight _ _ _ q909 _ (HeckeWeil.Money.payRight _ _ _ q845 _ q924)
   have q927 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999878624965998182104608988976266210587318679502848
     (Real.log 1)
   have q928 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q815 _ q927)
   have q929 := HeckeWeil.Money.payLeft _ _ _ q870 _ (HeckeWeil.Money.payRight _ _ _ q912 _ q928)
   let q930 := q846 + HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q931 := q909 + (q845 + (q930 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
   have q933 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   have q934 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payRight _ _ _ q827 _ q933)
   let q935 := q815 + HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104 (Real.log 1)
   let q936 := q912 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q935)
   have q937 := HeckeWeil.Money.payRight _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q869 _ q934)
   have q938 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q396
   have q939 := HeckeWeil.Money.payRight _ _ _ q845 _ (HeckeWeil.Money.payRight _ _ _ q930 _ q938)
   let q940 := q827 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   let q941 := q826 + q940
   let q942 := q869 + q941
   let q943 := q936 + q942
   have q944 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q909 _ q939)
   let q945 := q930 + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0)))
   let q946 := q909 + (q845 + q945)
   let q947 := q943 + q946
   have q948 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 10 (q943 + q931) q947 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q944
   have q949 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
   have q950 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) _ q949
   have q951 := HeckeWeil.Money.payRight _ _ _ q845 _ (HeckeWeil.Money.payRight _ _ _ q930 _ q950)
   have q952 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q909 _ q951)
   have q954 := HeckeWeil.Money.payLeaf 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000352534592199541587509513900569185258993168154624 235203172015752665945884528656838187758387199999999999999999999999999999999999999999999999999999998001789115569210390976867727580672945024825032704
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q955 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q954
   have q956 := HeckeWeil.Money.payRight _ _ _ q912 _ (HeckeWeil.Money.payLeft _ _ _ q935 _ q955)
   have q957 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payLeft _ _ _ q942 _ q956)
   have q958 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 27 q947
     (q912 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 918515685970516170965100493475386138977894399999999999999999999999999999999999999999999999999999998354323707768751978486381628149858204017993187328
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q935) + q942 + q946) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q957
   have q959 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log 1)
   have q960 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 918515685970516170965100493475386138977894399999999999999999999999999999999999999999999999999999998354323707768751978486381628149858204017993187328
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q815 _ q959)
   have q961 := HeckeWeil.Money.payLeft _ _ _ q942 _ (HeckeWeil.Money.payRight _ _ _ q912 _ q960)
   have q962 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q958 (HeckeWeil.Money.payLeft _ _ _ q946 _ q961)
   have q965 := HeckeWeil.Money.payLeaf 0 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q291
   have q966 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999973359412932870516944853077628654075275751981056 (Real.log 1)) _ q965
   have q967 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 918515685970516170965100493475386138977894399999999999999999999999999999999999999999999999999999998354323707768751978486381628149858204017993187328
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q966
   have q968 := HeckeWeil.Money.payLeft _ _ _ q942 _ (HeckeWeil.Money.payRight _ _ _ q912 _ q967)
   have q969 := HeckeWeil.Money.payLeft _ _ _ q945 _
     (@HeckeWeil.Money.payLeft 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q842 _ q844 q312
     (@HeckeWeil.Money.payRight 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 _ _ q841 q312
     (@HeckeWeil.Money.payLeaf 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q312)))
   let q970 := q427 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999973359412932870516944853077628654075275751981056 (Real.log 1)
   let q971 := q912 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 918515685970516170965100493475386138977894399999999999999999999999999999999999999999999999999999998354323707768751978486381628149858204017993187328
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970) + q942
   have q972 := HeckeWeil.Money.payRight _ _ _ q971 _ (HeckeWeil.Money.payRight _ _ _ q909 _ q969)
   have q974 := HeckeWeil.Money.payRight _ _ _ q884 _
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q890 q908 q773
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q834 q889 q773
     (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q773)))
   let q975 := q841 + HeckeWeil.Money.scale 90596777369030656512488855482633968618045439999999999999999999999999999999999999999999999999999999230318770441473632079978680253296245491043688460848200 q312
   let q976 := q975 + q844
   let q977 := q976 + q945
   have q978 := HeckeWeil.Money.payRight _ _ _ q971 _ (HeckeWeil.Money.payLeft _ _ _ q977 _ q974)
   have q979 := HeckeWeil.Money.payLeaf 918515685970516170965100493475386138977894399999999999999999999999999999999999999999999999999999998354323707768751978486381628149858204017993187328 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q980 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q979
   have q981 := HeckeWeil.Money.payRight _ _ _ q912 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q980)
   let q982 := HeckeWeil.Money.scale 0 q773
   have q983 := HeckeWeil.Money.payLeft _ _ _ (q884 + (q889 + q982 + q908) + q977) _ (HeckeWeil.Money.payLeft _ _ _ q942 _ q981)
   have q984 := HeckeWeil.Money.payRight _ _ _ q884 _ (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ _ q908 q772
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q889 q833 q982 q772
     (@HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q772)))
   let q985 := q912 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 935938143156868220294425273375892671404441599999999999999999999999999999999999999999999999999999998206308086699804600040223682044722866612424671232
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970)
   have q986 := HeckeWeil.Money.payRight _ _ _ (q985 + q942) _ (HeckeWeil.Money.payLeft _ _ _ q977 _ q984)
   have q988 := HeckeWeil.Money.payLeft _ _ _ q941 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q823 q868 q775
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q822 _ q775
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q775)))
   let q989 := q833 + q982
   let q990 := q884 + (q989 + q908)
   let q991 := q990 + q977
   have q992 := HeckeWeil.Money.payLeft _ _ _ q991 _ (HeckeWeil.Money.payRight _ _ _ q985 _ q988)
   have q993 := HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q776
   let q994 := HeckeWeil.Money.scale 0 q775
   have q995 := HeckeWeil.Money.payRight _ _ _ q868 _ (HeckeWeil.Money.payRight _ _ _ q994 _ q993)
   have q996 := HeckeWeil.Money.payRight _ _ _ q985 _ (HeckeWeil.Money.payLeft _ _ _ q941 _ q995)
   have q997 := HeckeWeil.Money.payLeft _ _ _ q941 _ (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q868 q776
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q994 q776
     (@HeckeWeil.Money.payLeaf 26133685779528073993987169850759798639820799999999999999999999999999999999999999999999999999999999777976568396578932330763080842296993891647225856 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q776)))
   have q998 := HeckeWeil.Money.payLeft _ _ _ q991 _ (HeckeWeil.Money.payRight _ _ _ q985 _ q997)
   have q999 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q991 _ q996) q998
   let q1001 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999703968757862105243107684107789729325188862967808 q776
   let q1002 := q868 + (q994 + q1001)
   have q1003 := HeckeWeil.Money.payRight _ _ _ q1002 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q826 q940 q778
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q825 _ q778
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q778)))
   have q1004 := HeckeWeil.Money.payLeft _ _ _ q991 _ (HeckeWeil.Money.payRight _ _ _ q985 _ q1003)
   have q1005 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q779
   let q1006 := HeckeWeil.Money.scale 0 q778
   have q1007 := HeckeWeil.Money.payLeft _ _ _ q940 _ (HeckeWeil.Money.payRight _ _ _ q1006 _ q1005)
   have q1008 := HeckeWeil.Money.payRight _ _ _ q985 _ (HeckeWeil.Money.payRight _ _ _ q1002 _ q1007)
   let q1009 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q779
   have q1010 := HeckeWeil.Money.payLeft _ _ _ (q1006 + q1009 + q940) _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q868 q775
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q994 q822 q1001 q775
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q775)))
   have q1011 := HeckeWeil.Money.payLeft _ _ _ q991 _ (HeckeWeil.Money.payRight _ _ _ q985 _ q1010)
   have q1012 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q991 _ q1008) q1011
   let q1016 := q868 + (q822 + q1001)
   have q1017 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q762
   have q1018 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))) _ q1017
   have q1019 := HeckeWeil.Money.payRight _ _ _ (q1006 + q1009) _ q1018
   have q1020 := HeckeWeil.Money.payRight _ _ _ q985 _ (HeckeWeil.Money.payRight _ _ _ q1016 _ q1019)
   let q1021 := HeckeWeil.Money.scale 0 q762
   have q1022 := HeckeWeil.Money.payRight _ _ _ (q1006 + q1009) _ (HeckeWeil.Money.payRight _ _ _ q1021 _ q933)
   have q1023 := HeckeWeil.Money.payRight _ _ _ q985 _ (HeckeWeil.Money.payRight _ _ _ q1016 _ q1022)
   have q1024 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q778
   let q1025 := q1021 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   have q1026 := HeckeWeil.Money.payLeft _ _ _ q1025 _ (HeckeWeil.Money.payLeft _ _ _ q1009 _ q1024)
   have q1027 := HeckeWeil.Money.payRight _ _ _ q985 _ (HeckeWeil.Money.payRight _ _ _ q1016 _ q1026)
   have q1028 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q991 _ q1023) (HeckeWeil.Money.payLeft _ _ _ q991 _ q1027)
   let q1030 := HeckeWeil.Money.scale 0 q318 + HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1031 := q1030 + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0)))
   have q1032 := HeckeWeil.Money.payLeft _ _ _ q1031 _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 _ q844 q975 _ (@HeckeWeil.Money.payLeft 47367223467344206167932050681221743978536239104 _ _ q843 _
     (@HeckeWeil.Money.payLeaf 0 47367223467344206167932050681221743978536239104 _)))
   let q1033 := q825 + q1009 + q1025
   let q1034 := q1016 + q1033
   let q1035 := q985 + q1034
   have q1036 := HeckeWeil.Money.payRight _ _ _ q1035 _ (HeckeWeil.Money.payRight _ _ _ q990 _ q1032)
   have q1037 := HeckeWeil.Money.payLeaf 0 47367223467344206167932050681221743978536239104 q318
   have q1038 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1037
   have q1039 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998519843789310526215538420538948646625944314839040 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q1038
   have q1040 := HeckeWeil.Money.payRight _ _ _ q990 _ (HeckeWeil.Money.payRight _ _ _ q976 _ q1039)
   have q1041 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1036 (HeckeWeil.Money.payRight _ _ _ q1035 _ q1040)
   have q1042 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104 q314
   have q1043 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1042
   have q1044 := HeckeWeil.Money.payLeft _ _ _ q1031 _ (HeckeWeil.Money.payRight _ _ _ q975 _ q1043)
   have q1045 := HeckeWeil.Money.payRight _ _ _ q1035 _ (HeckeWeil.Money.payRight _ _ _ q990 _ q1044)
   have q1047 := HeckeWeil.Money.payLeaf 252625629202104715275209308557344720184934399999999999999999999999999999999999999999999999999999998137976835304328249538302085562868071490473951232 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000068331251395476350501921596481854795121950720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1048 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1047
   have q1049 := HeckeWeil.Money.payRight _ _ _ q912 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1048)
   let q1050 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208 q314
   let q1051 := q975 + q1050
   let q1052 := q990 + (q1051 + q1031)
   have q1053 := HeckeWeil.Money.payLeft _ _ _ q1052 _ (HeckeWeil.Money.payLeft _ _ _ q1034 _ q1049)
   let q1054 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 252625629202104715275209308557344720184934399999999999999999999999999999999999999999999999999999998137976835304328249538302085562868071490473951232
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970
   let q1055 := q912 + q1054 + q1034 + q1052
   have q1056 := HeckeWeil.Money.payScale 68331251395476350501921596481854795121950720000000000000000000000000000000000000000000000000000000006833125139547635050192159648185479512195072 10000 q1055 (q1035 + q1052) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1053
   have q1057 := HeckeWeil.Money.payLeft _ _ _ q1034 _
     (@HeckeWeil.Money.payLeft 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 q912 _ q1054 _
     (@HeckeWeil.Money.payLeft 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 _ _ q900 _
     (@HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 _)))
   let q1058 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000094734446934688412335864101362443487957072478208 1 + q900
   let q1059 := q1058 + q1054 + q1034
   let q1060 := q1059 + q1052
   have q1061 := HeckeWeil.Money.payScale 68331251395476350501921596481854795121950720000000000000000000000000000000000000000000000000000000006833125139547635050192159648185479512195072 6932 q1055 q1060 1
     (HeckeWeil.Money.payLeft _ _ _ q1052 _ q1057)
   have q1063 := HeckeWeil.Money.payRight _ _ _ q1059 _ (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 _ _ q990 _
     (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 _ q1031 q1051 _
     (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 _ _ q1030 _ q938)))
   let q1064 := q990 + (q1051 + (q1030 + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
   let q1065 := q1059 + q1064
   have q1066 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999819316868812320094670217350945879715081093120 4096 q1065 q1060 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q1063
   have q1067 := HeckeWeil.Money.payLeaf 252625629202104715275209308557344720184934399999999999999999999999999999999999999999999999999999998137976835304328249538302085562868071490473951232 404553198973130715750019486410443432394751999999999999999999999999999999999999999999999999999999996563045478547952840816874449692523940272553328640
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1068 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1067
   have q1069 := HeckeWeil.Money.payRight _ _ _ q1058 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1068)
   have q1070 := HeckeWeil.Money.payLeft _ _ _ q1064 _ (HeckeWeil.Money.payLeft _ _ _ q1034 _ q1069)
   let q1071 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 657178828175235431025228794967788152579686399999999999999999999999999999999999999999999999999999994701022313852281090355176535255392011763027279872
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970
   let q1072 := q1058 + q1071 + q1034
   have q1073 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999819316868812320094670217350945879715081093120 19022 q1065 (q1072 + q1064) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1070
   have q1076 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q318) _ q923
   have q1077 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999259921894655263107769210269474323312972157419520 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q1076
   have q1078 := HeckeWeil.Money.payRight _ _ _ q990 _ (HeckeWeil.Money.payRight _ _ _ q1051 _ q1077)
   have q1079 := HeckeWeil.Money.payRight _ _ _ q990 _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 _ q847 q1051 q318 (@HeckeWeil.Money.payLeft 47367223467344206167932050681221743978536239104 _ _ _ q318
     (@HeckeWeil.Money.payLeft 47367223467344206167932050681221743978536239104 _ q846 _ q318 q1037)))
   have q1081 := HeckeWeil.Money.payLeft _ _ _ q1050 _
     (@HeckeWeil.Money.payRight 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 _ _ q841 q312
     (@HeckeWeil.Money.payLeaf 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q312))
   have q1082 := HeckeWeil.Money.payRight _ _ _ q990 _ (HeckeWeil.Money.payLeft _ _ _ q847 _ q1081)
   let q1083 := q842 + q1050 + q847
   have q1084 := HeckeWeil.Money.payLeft _ _ _ (q990 + q1083) _
     (@HeckeWeil.Money.payLeft 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 _ _ q1034 q287
     (@HeckeWeil.Money.payLeft 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q1058 _ q1071 q287
     (@HeckeWeil.Money.payRight 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q900 q893 _ q287
     (HeckeWeil.Money.payRight _ _ _ q892 _ q897))))
   have q1086 := HeckeWeil.Money.payRight _ _ _ q989 _
     (@HeckeWeil.Money.payLeft 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q836 _ q837 q304
     (@HeckeWeil.Money.payLeaf 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q304))
   have q1087 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payRight _ _ _ q884 _ q1086)
   have q1088 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000094734446934688412335864101362443487957072478208 1 + q893 + q1071 + q1034) _ q1087
   have q1089 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000094734446934688412335864101362443487957072478208 1) _
     (@HeckeWeil.Money.payLeft 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q892 _ q819 q284
     (@HeckeWeil.Money.payLeaf 2334609262971174610129520506667875345157324799999999999999999999999999999999999999999999999999999980165906776761051288214835221911864787653818843136000 452983886845153282562444277413169843090227199999999999999999999999999999999999999999999999999999996151593852207368160399893401266481227455218442304241 q284))
   have q1090 := HeckeWeil.Money.payLeft _ _ _ q1034 _ (HeckeWeil.Money.payLeft _ _ _ q1071 _ q1089)
   let q1091 := q884 + (q989 + q838) + q1083
   have q1093 := HeckeWeil.Money.payLeft _ _ _ q1033 _
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q823 _ q868 q776
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ q1001 q822 q776
     (@HeckeWeil.Money.payLeaf 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q776)))
   let q1094 := HeckeWeil.Money.scale 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999976317500628968419448614728623178346015109037285440241 q284 + q819
   let q1095 := HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000094734446934688412335864101362443487957072478208 1 + q1094
   let q1096 := q1095 + q1071
   have q1097 := HeckeWeil.Money.payLeft _ _ _ q1091 _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1093)
   have q1098 := HeckeWeil.Money.payLeaf 0 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q773
   have q1099 := HeckeWeil.Money.payLeft _ _ _ q838 _ (HeckeWeil.Money.payRight _ _ _ q833 _ q1098)
   have q1100 := HeckeWeil.Money.payLeft _ _ _ q1083 _ (HeckeWeil.Money.payRight _ _ _ q884 _ q1099)
   let q1101 := q869 + q1033
   have q1102 := HeckeWeil.Money.payRight _ _ _ (q1096 + q1101) _ q1100
   let q1105 := q884 + q839 + q1083
   have q1106 := HeckeWeil.Money.payLeft _ _ _ q1105 _
     (@HeckeWeil.Money.payLeft 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q1096 _ q1101 q291
     (@HeckeWeil.Money.payRight 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q1071 _ q1095 q291
     (@HeckeWeil.Money.payRight 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q970 _ _ q291 q966)))
   let q1108 := q815 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999973359412932870516944853077628654075275751981056 (Real.log 1)
   let q1109 := q1095 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 657178828175235431025228794967788152579686399999999999999999999999999999999999999999999999999999994701022313852281090355176535255392011763027279872
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1108)
   have q1110 := HeckeWeil.Money.payRight _ _ _ q1109 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q1033 q869 q779
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q826 _ q1025 q779
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q1009 q825 q779 q1005)))
   have q1111 := HeckeWeil.Money.payLeaf 657178828175235431025228794967788152579686399999999999999999999999999999999999999999999999999999994701022313852281090355176535255392011763027279872 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1111
   have q1113 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payLeft _ _ _ q1108 _ q1112)
   let q1114 := q826 + q1025
   let q1115 := q869 + q1114
   have q1116 := HeckeWeil.Money.payLeft _ _ _ q1105 _ (HeckeWeil.Money.payLeft _ _ _ q1115 _ q1113)
   let q1117 := q1095 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 674601285361587480354553574868294685006233599999999999999999999999999999999999999999999999999999994553006692783333711909018589150256674357458763776
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1108)
   have q1118 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 2 (q1109 + q1115 + q1105) (q1117 + q1115 + q1105)
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1116
   have q1119 := HeckeWeil.Money.payLeft _ _ _ q1114 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q868 _ q823 q771
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q821 q771 q859))
   have q1120 := HeckeWeil.Money.payLeft _ _ _ q1105 _ (HeckeWeil.Money.payRight _ _ _ q1117 _ q1119)
   have q1122 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q266 q297
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q298 q883 q297
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q297)))
   let q1123 := q824 + q1114
   let q1124 := q1117 + q1123
   have q1125 := HeckeWeil.Money.payRight _ _ _ q1124 _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1122)
   have q1126 := HeckeWeil.Money.payLeaf 674601285361587480354553574868294685006233599999999999999999999999999999999999999999999999999999994553006692783333711909018589150256674357458763776 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1126
   have q1128 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payLeft _ _ _ q1108 _ q1127)
   let q1129 := HeckeWeil.Money.scale 0 q297
   let q1130 := q266 + (q883 + q1129) + q839 + q1083
   have q1131 := HeckeWeil.Money.payLeft _ _ _ q1130 _ (HeckeWeil.Money.payLeft _ _ _ q1123 _ q1128)
   let q1132 := q1095 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507199999999999999999999999999999999999999999999999999999994478998882248860022685939616097689005654674505728
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1108)
   have q1133 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 1 (q1124 + q1130) (q1132 + q1123 + q1130) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1131
   have q1134 := HeckeWeil.Money.payRight _ _ _ q824 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q1025 _ q826 q762
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q1021 q827 _ q762 q1017))
   have q1135 := HeckeWeil.Money.payLeft _ _ _ q1130 _ (HeckeWeil.Money.payRight _ _ _ q1132 _ q1134)
   have q1137 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q266 q267
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q268 q883 q1129 q267
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q267)))
   let q1138 := q1132 + q829
   have q1139 := HeckeWeil.Money.payRight _ _ _ q1138 _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1137)
   have q1140 := HeckeWeil.Money.payLeft _ _ _ q839 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q831 q266 q297
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q1129 q298 q268 q297
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q297)))
   have q1141 := HeckeWeil.Money.payRight _ _ _ q1138 _ (HeckeWeil.Money.payLeft _ _ _ q1083 _ q1140)
   have q1144 := HeckeWeil.Money.payRight _ _ _ q1138 _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 _ q1083 q840 q314 (@HeckeWeil.Money.payLeft 47367223467344206167932050681221743978536239104 _ _ q847 q314
     (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 _ q1050 q842 q314 q1043)))
   have q1145 := HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104 q307
   have q1146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 q312) _ q1145
   have q1147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q843) _ q1146
   have q1148 := HeckeWeil.Money.payRight _ _ _ q840 _ (HeckeWeil.Money.payLeft _ _ _ q847 _ q1147)
   have q1150 := HeckeWeil.Money.payLeaf 683312513954763505019215964818547951219507199999999999999999999999999999999999999999999999999999994194795541444794785678347312010358541783457071104 284203340804065237007592304087330463871217434624
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1150
   have q1152 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payLeft _ _ _ q1108 _ q1151)
   let q1153 := q842 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q843) + q847
   let q1154 := q840 + q1153
   have q1155 := HeckeWeil.Money.payLeft _ _ _ q1154 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q1152)
   let q1156 := q1095 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507199999999999999999999999999999999999999999999999999999994194795541444794785678347312010358541783457071104
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1108) + q829
   have q1157 := HeckeWeil.Money.payScale 47367223467344206167932050681221743978536239104 6 (q1156 + q1154) (q1138 + q1154) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1155
   have q1158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1157 (HeckeWeil.Money.payRight _ _ _ q1138 _ q1148)
   have q1159 := HeckeWeil.Money.payRight _ _ _ q832 _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 q838 _ q835 q306 (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 q837 _ q836 q306
     (@HeckeWeil.Money.payLeaf 47367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104 q306)))
   have q1160 := HeckeWeil.Money.payRight _ _ _ q1156 _ (HeckeWeil.Money.payLeft _ _ _ q1153 _ q1159)
   let q1162 := HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000257800145264853175173649799206741771036095676416
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1108
   have q1163 := HeckeWeil.Money.payLeaf 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 47367223467344206167932050681221743978536239104 1
   have q1164 := HeckeWeil.Money.payLeft _ _ _ q1162 _ (HeckeWeil.Money.payLeft _ _ _ q1094 _ q1163)
   let q1165 := q832 + (q835 + (q836 + HeckeWeil.Money.scale 94734446934688412335864101362443487957072478208 q306)) + q1153
   have q1166 := HeckeWeil.Money.payLeft _ _ _ q1165 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q1164)
   have q1167 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 q1154 _ _ q306 (HeckeWeil.Money.payLeft _ _ _ q1153 _ q1159)) q1166
   have q1168 := HeckeWeil.Money.payLeaf 683312513954763505019215964818547951219507199999999999999999999999999999999999999999999999999999994194795541444794785678347312010358541783457071104 6063004603820058389495302487196383229252638605312
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1168
   have q1170 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payLeft _ _ _ q1108 _ q1169)
   have q1171 := HeckeWeil.Money.payLeft _ _ _ q1165 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q1170)
   let q1172 := q1156 + q1165
   have q1173 := HeckeWeil.Money.payScale 47367223467344206167932050681221743978536239104 128 q1172 (q1095 + q1162 + q829 + q1165) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1171
   have q1174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1167 (HeckeWeil.Money.payNeg _ _ _ _ q1173)
   have q1175 := HeckeWeil.Money.payScale 139199759 340282366920938463463374607431768211456
     (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1 + q1094 + q1162 + q829 + q1154) q1172 q690 q1174
   have q1176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 473672234673442061679320506812217439785362391040000000000000000000000000000000000000000000000000000047367223467344206167932050681221743978536239104 1) _
     (@HeckeWeil.Money.payLeft 139199759 _ _ q819 q284
     (@HeckeWeil.Money.payLeaf 2787593149816327892691964784081045188247551999999999999999999999999999999999999999999999999999999976317500628968419448614728623178346015109037285440241 139199759 q284))
   have q1177 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payLeft _ _ _ q1162 _ q1176)
   have q1179 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 47367223467344206167932050681221743978536239104
     (Real.log 1)
   have q1180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000257800145264853175173649799206741771036095676416
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q815 _ q1179)
   have q1181 := HeckeWeil.Money.payLeft _ _ _ q829 _ (HeckeWeil.Money.payRight _ _ _ q851 _ q1180)
   have q1182 := HeckeWeil.Money.payLeaf 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000257800145264853175173649799206741771036095676416 94734446934688412335864101362443487957072478208
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1182
   have q1184 := HeckeWeil.Money.payRight _ _ _ q851 _ (HeckeWeil.Money.payLeft _ _ _ q816 _ q1183)
   have q1185 := HeckeWeil.Money.payLeft _ _ _ q1154 _ (HeckeWeil.Money.payLeft _ _ _ q829 _ q1184)
   have q1186 := HeckeWeil.Money.payScale 47367223467344206167932050681221743978536239104 2 (q851 + (HeckeWeil.Money.scale 47367223467344206167932050681221743978536239104
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 683312513954763505019215964818547951219507200000000000000000000000000000000000000000000000000000000257800145264853175173649799206741771036095676416
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q816) + q829 + q1154) (q852 + q1154) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1185
   have q1187 := HeckeWeil.Money.payLeft _ _ _ q847 _ (@HeckeWeil.Money.payRight 47367223467344206167932050681221743978536239104 _ q844 q842 _ (@HeckeWeil.Money.payLeft 47367223467344206167932050681221743978536239104 _ _ q843 _
     (@HeckeWeil.Money.payLeaf 0 47367223467344206167932050681221743978536239104 _)))
   have q1188 := HeckeWeil.Money.payRight _ _ _ q852 _ (HeckeWeil.Money.payRight _ _ _ q840 _ q1187)
   have q1189 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1197 := fun (q769 : q770 = HeckeWeil.Money.scale 320000 q284 → q771 = -q770 → q265 = HeckeWeil.Money.scale 88000 q284 → q267 = -q265 → q772 = HeckeWeil.Money.scale 90000 q284 → q304 = q617 → Real.log 1 = 0 → Real.log
     (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0) → Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q312 = q291 → q773 = q774 → q775 = q777 → q778 = q780 → q762 = q781 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q312 ≤ q287 → q304 ≤ q284 → q776 ≤ q773 → 0 < q291 → q779 < q782 → q297 < q763 → q267 < q297 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q783 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q690 ≤ q284) (q784 : HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q307 < q306) (q785 : q314 ≤ q307) (q786 : q267 < q297)
     (q787 : q779 < q782) (q788 : q314 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q318) (q789 : 0 < q291) (q790 : q762 = q781) (q791 : q778 = q780) (q792 : q775 = q777) (q793 : q776 ≤ q773) (q794 : q773 = q774)
     (q795 : q304 ≤ q284) (q796 : q312 ≤ q287) (q797 : q312 = q291) (q798 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q318)
     (q799 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q800 : Real.log
     (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q801 : Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 10
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)) (q802 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q803 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q804 : Real.log 1 = 0) (q805 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q806 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q807 : q304 = q617) (q808 : q772 = HeckeWeil.Money.scale 90000 q284) (q809 : q267 = -q265) (q810 : q265 = HeckeWeil.Money.scale 88000 q284) (q811 : q771 = -q770) (q812 : q770 = HeckeWeil.Money.scale 320000 q284)
     (q813 : @LT.lt ℝ _ 0 1) => have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q853 q857 (HeckeWeil.Money.flipEq _ _ q812) :); have q866 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q862 (HeckeWeil.Money.payNeg _ _ _ _ q865)
     (HeckeWeil.Money.weakenEq _ _ q811) :); have q878 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q871 _ q867) q877 (HeckeWeil.Money.weakenEq _ _ q810) :); have q879 := (HeckeWeil.Money.stepLL _ _ _ q858
     (HeckeWeil.Money.stepLL _ _ _ q866 q878) :); have q882 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payNeg 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ _ q265
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q875 q849 q876 q265 q867)) q881
     (HeckeWeil.Money.flipEq _ _ q809) :); have q896 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q886 q895 (HeckeWeil.Money.weakenEq _ _ q808) :); have q905 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q902 q904 (HeckeWeil.Money.flipEq _ _ q807) :);
     have q921 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q915 q920 (@HeckeWeil.Money.flipEq _ _ q806) :); have q922 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q882 q896) (HeckeWeil.Money.stepLL _ _ _ q905 q921) :);
     have q926 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q919 (HeckeWeil.Money.payRight _ _ _ q913 _ q925) (@HeckeWeil.Money.flipEq _ _ q805) :); have q932 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q931 _ q929)
     (@HeckeWeil.Money.payZero 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999878624965998182104608988976266210587318679502848 _) (HeckeWeil.Money.weakenEq _ _ q804) :);
     have q953 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q931 _ q937) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q948 q952) (@HeckeWeil.Money.weakenEq _ _ q801) :);
     have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q952 q962 (@HeckeWeil.Money.weakenEq _ _ q800) :); have q964 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q926 q932) (HeckeWeil.Money.stepLL _ _ _ q953 q963) :);
     have q973 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q946 _ q968) q972 (HeckeWeil.Money.flipEq _ _ q797) :); have q987 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q978 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q983 q986)
     (HeckeWeil.Money.weakenEq _ _ q794) :); have q1000 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q992 q999 (HeckeWeil.Money.weakenEq _ _ q792) :); have q1013 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1004 q1012
     (HeckeWeil.Money.weakenEq _ _ q791) :); have q1014 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q973 q987) (HeckeWeil.Money.stepLL _ _ _ q1000 q1013) :); have q1015 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q879 q922) (HeckeWeil.Money.stepLL _ _ _ q964 q1014) :); have q1029 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q991 _ q1020) q1028 (HeckeWeil.Money.weakenEq _ _ q790) :);
     have q1046 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1041 q1045 (@HeckeWeil.Money.flipEq q314 _ q788) :); have q1062 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1056 q1061 q802 :);
     have q1074 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1066 q1073 q799 :); have q1075 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1029 q1046) (HeckeWeil.Money.stepTL _ _ _ q1062 q1074) :);
     have q1080 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1072 _ q1078) (HeckeWeil.Money.payRight _ _ _ q1072 _ q1079) q798 :); have q1085 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1072 _ q1082) q1084 q796 :); have q1092 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1088 (HeckeWeil.Money.payLeft _ _ _ q1091 _ q1090) q795 :);
     have q1103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1097 q1102 q793 :); have q1104 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1080 q1085) (HeckeWeil.Money.stepLL _ _ _ q1092 q1103) :);
     have q1107 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 45298388684515328256244427741316984309022719999999999999999999999999999999999999999999999999999999615159385220736816039989340126648122745521844230424100 _) q1106 q789 :);
     have q1121 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1105 _ q1110) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1118 q1120) q787 :); have q1142 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1139 q1141 q786 :);
     have q1149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1144 (HeckeWeil.Money.payRight _ _ _ q1138 _ q1148) q785 :); have q1161 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1158 q1160 q784 :); have q1178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1175
     (HeckeWeil.Money.payLeft _ _ _ q1154 _ q1177) q783 :); have q1196 := (fun (q814 : q297 < q763) => have q1136 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1125 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1133 q1135) q814 :);
     have q1143 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1107 q1121) (HeckeWeil.Money.stepTT _ _ _ q1136 q1142) :);
     have q1190 := (q769 q812 q811 q810 q809 q808 q807 q804 q801 q800 q797 q794 q792 q791 q790 q803 q799 q796 q795 q793 q789 q787 q814 q786 :); have q1191 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _
     (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1189 2) q813 q1190 :); have q1192 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1154 _ q1181)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1186 q1188) q1191 :); have q1193 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1149 q1161) (HeckeWeil.Money.stepLL _ _ _ q1178 q1192) :);
     have q1194 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1075 q1104) (HeckeWeil.Money.stepTT _ _ _ q1143 q1193) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1015 q1194) :) :);
     (HeckeWeil.Money.refuteLt _ _ q1196 :)
   let q1222 := HeckeWeil.Money.scale 18149376 q775
   let q1223 := HeckeWeil.Money.scale 18149376 q778
   let q1224 := q1222 + (HeckeWeil.Money.scale 36298752 q776 + q1223)
   let q1225 := HeckeWeil.Money.scale 18149376 (Real.log 1) + (HeckeWeil.Money.scale 18149376 q770 + HeckeWeil.Money.scale 18149376 q771) + q1224
   have q1226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 556718713 1) _ (HeckeWeil.Money.payLeaf 0 5807800320000 q284)
   let q1227 := HeckeWeil.Money.scale 94376755200000 q287
   let q1228 := HeckeWeil.Money.scale 94376755200000 q291
   let q1229 := HeckeWeil.Money.scale 2226874852 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1228
   let q1230 := q1227 + q1229
   have q1231 := HeckeWeil.Money.payLeft _ _ _ q1225 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1226)
   let q1232 := HeckeWeil.Money.scale 18149376 q779
   let q1233 := HeckeWeil.Money.scale 18149376 q762
   let q1234 := q1232 + (q1233 + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0)))
   let q1235 := HeckeWeil.Money.scale 18149376 q265
   let q1236 := HeckeWeil.Money.scale 18149376 q297
   let q1237 := HeckeWeil.Money.scale 18149376 q267 + q1236
   let q1238 := HeckeWeil.Money.scale 36298752 q772
   let q1239 := HeckeWeil.Money.scale 36298752 q773
   let q1240 := HeckeWeil.Money.scale 943767552000 q304
   let q1241 := q1239 + q1240
   let q1242 := HeckeWeil.Money.scale 94376755200000 q312
   let q1243 := q1242 + (HeckeWeil.Money.scale 181493760 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))
   let q1244 := q1238 + q1241 + q1243
   let q1245 := q1234 + (q1235 + q1237) + q1244
   let q1246 := HeckeWeil.Money.scale 556718713 1 + HeckeWeil.Money.scale 0 q284 + q1230
   have q1247 := HeckeWeil.Money.payScale 18149376 320000 (q1246 + q1225 + q1245) (HeckeWeil.Money.scale 556718713 1 + HeckeWeil.Money.scale 5807800320000 q284 + q1230 + q1225 + q1245) q284 (HeckeWeil.Money.payLeft _ _ _ q1245 _ q1231)
   have q1248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18149376 q771) _ (HeckeWeil.Money.payLeaf 18149376 18149376 q770)
   have q1249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18149376 (Real.log 1)) _ q1248
   have q1250 := HeckeWeil.Money.payRight _ _ _ q1246 _ (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1249)
   have q1252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36298752 q770) _ (HeckeWeil.Money.payLeaf 0 18149376 q771)
   have q1253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18149376 (Real.log 1)) _ q1252
   have q1254 := HeckeWeil.Money.payRight _ _ _ q1246 _ (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1253)
   have q1255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q771) _ (HeckeWeil.Money.payLeaf 18149376 18149376 q770)
   have q1256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18149376 (Real.log 1)) _ q1255
   have q1257 := HeckeWeil.Money.payRight _ _ _ q1246 _ (HeckeWeil.Money.payLeft _ _ _ q1224 _ q1256)
   have q1258 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1245 _ q1257)
   have q1260 := HeckeWeil.Money.payLeft _ _ _ q1244 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1234 q265 (@HeckeWeil.Money.payLeft 18149376 _ q1235 q1237 q265 (@HeckeWeil.Money.payLeaf 0 18149376 q265)))
   let q1261 := HeckeWeil.Money.scale 18149376 q770 + HeckeWeil.Money.scale 0 q771
   let q1262 := HeckeWeil.Money.scale 18149376 (Real.log 1) + q1261
   let q1263 := q1262 + q1224
   let q1264 := q1246 + q1263
   have q1265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 556718713 1) _ (HeckeWeil.Money.payLeaf 0 1597145088000 q284)
   have q1266 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1265)
   let q1267 := q1234 + (HeckeWeil.Money.scale 0 q265 + q1237) + q1244
   let q1268 := HeckeWeil.Money.scale 556718713 1 + HeckeWeil.Money.scale 1597145088000 q284 + q1230 + q1263
   have q1269 := HeckeWeil.Money.payScale 18149376 88000 (q1264 + q1267) (q1268 + q1267) q284 (HeckeWeil.Money.payLeft _ _ _ q1267 _ q1266)
   have q1272 := HeckeWeil.Money.payRight _ _ _ q1234 _ (@HeckeWeil.Money.payRight 18149376 q1237 _ q1235 q267 (@HeckeWeil.Money.payLeft 18149376 _ _ q1236 q267 (@HeckeWeil.Money.payLeaf 18149376 18149376 q267)))
   have q1273 := HeckeWeil.Money.payRight _ _ _ q1268 _ (HeckeWeil.Money.payLeft _ _ _ q1244 _ q1272)
   let q1275 := q1235 + (HeckeWeil.Money.scale 36298752 q267 + q1236)
   let q1276 := q1234 + q1275
   have q1277 := HeckeWeil.Money.payRight _ _ _ q1276 _ (@HeckeWeil.Money.payLeft 36298752 _ _ q1243 q772 (@HeckeWeil.Money.payLeft 36298752 q889 q1238 q1241 q772 (@HeckeWeil.Money.payLeaf 0 36298752 q772)))
   have q1278 := HeckeWeil.Money.payLeaf 1597145088000 3266887680000 q284
   have q1279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 556718713 1) _ q1278
   have q1280 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1279)
   let q1281 := q1276 + (q889 + q1241 + q1243)
   let q1282 := HeckeWeil.Money.scale 556718713 1 + HeckeWeil.Money.scale 4864032768000 q284
   let q1283 := q1282 + q1230 + q1263 + q1281
   have q1284 := HeckeWeil.Money.payScale 36298752 90000 (q1268 + q1281) q1283 q284 (HeckeWeil.Money.payLeft _ _ _ q1281 _ q1280)
   have q1286 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (@HeckeWeil.Money.payRight 94376755200000 _ q1230 q1282 q287 (@HeckeWeil.Money.payLeft 94376755200000 q362 q1227 q1229 q287 (@HeckeWeil.Money.payLeaf 0 94376755200000 q287)))
   let q1287 := q1282 + (q362 + q1229)
   let q1288 := q1287 + q1263
   have q1289 := HeckeWeil.Money.payScale 943767552000 100 (q1288 + q1281) q1283 q287 (HeckeWeil.Money.payLeft _ _ _ q1281 _ q1286)
   have q1290 := HeckeWeil.Money.payLeft _ _ _ q1243 _ (@HeckeWeil.Money.payRight 943767552000 q1241 _ q889 q304 (@HeckeWeil.Money.payRight 943767552000 q1240 _ q1239 q304 (@HeckeWeil.Money.payLeaf 943767552000 943767552000 q304)))
   have q1291 := HeckeWeil.Money.payRight _ _ _ q1288 _ (HeckeWeil.Money.payRight _ _ _ q1276 _ q1290)
   have q1294 := HeckeWeil.Money.payRight _ _ _ q1287 _ (@HeckeWeil.Money.payLeft 18149376 _ q1262 q1224 _ (@HeckeWeil.Money.payLeft 18149376 _ _ q1261 _ (@HeckeWeil.Money.payLeaf 0 18149376 _)))
   let q1295 := HeckeWeil.Money.scale 1887535104000 q304
   let q1296 := q889 + (q1239 + q1295)
   let q1297 := q1296 + q1243
   have q1298 := HeckeWeil.Money.payLeft _ _ _ (q1276 + q1297) _ q1294
   have q1300 := HeckeWeil.Money.payLeaf 0 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   have q1301 := HeckeWeil.Money.payRight _ _ _ q1232 _ (HeckeWeil.Money.payRight _ _ _ q1233 _ q1300)
   have q1302 := HeckeWeil.Money.payLeft _ _ _ q1297 _ (HeckeWeil.Money.payLeft _ _ _ q1275 _ q1301)
   let q1303 := HeckeWeil.Money.scale 0 (Real.log 1) + q1261 + q1224
   let q1304 := q1287 + q1303
   have q1305 := HeckeWeil.Money.payLeaf 181493760 181493760 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q1306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q1305
   have q1307 := HeckeWeil.Money.payRight _ _ _ q1296 _ (HeckeWeil.Money.payRight _ _ _ q1242 _ q1306)
   let q1308 := q1233 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   let q1309 := q1232 + q1308 + q1275
   have q1310 := HeckeWeil.Money.payRight _ _ _ q1304 _ (HeckeWeil.Money.payRight _ _ _ q1309 _ q1307)
   let q1311 := q1309 + (q1296 + (q1242 + (HeckeWeil.Money.scale 362987520 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
   let q1312 := q1304 + q1311
   have q1313 := HeckeWeil.Money.payScale 18149376 10 (q1304 + (q1309 + q1297)) q1312 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1310
   have q1314 := HeckeWeil.Money.payLeaf 18149376 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
   have q1315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 362987520 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1314
   have q1316 := HeckeWeil.Money.payRight _ _ _ q1296 _ (HeckeWeil.Money.payRight _ _ _ q1242 _ q1315)
   have q1317 := HeckeWeil.Money.payRight _ _ _ q1304 _ (HeckeWeil.Money.payRight _ _ _ q1309 _ q1316)
   have q1319 := HeckeWeil.Money.payRight _ _ _ q1282 _ (@HeckeWeil.Money.payRight 490033152 q1229 _ q362 _ (@HeckeWeil.Money.payLeft 490033152 _ _ q1228 _ (@HeckeWeil.Money.payLeaf 2226874852 490033152 _)))
   have q1320 := HeckeWeil.Money.payLeft _ _ _ q1311 _ (HeckeWeil.Money.payLeft _ _ _ q1303 _ q1319)
   let q1321 := q1282 + (q362 + (HeckeWeil.Money.scale 2716908004 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1228))
   have q1322 := HeckeWeil.Money.payScale 18149376 27 q1312 (q1321 + q1303 + q1311) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1320
   have q1323 := HeckeWeil.Money.payRight _ _ _ q1321 _ (@HeckeWeil.Money.payLeft 18149376 _ q1262 q1224 _ (@HeckeWeil.Money.payLeft 18149376 _ _ q1261 _ (@HeckeWeil.Money.payLeaf 0 18149376 _)))
   have q1324 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1322 (HeckeWeil.Money.payLeft _ _ _ q1311 _ q1323)
   have q1327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2716908004 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 94376755200000 q291)
   have q1328 := HeckeWeil.Money.payRight _ _ _ q1282 _ (HeckeWeil.Money.payRight _ _ _ q362 _ q1327)
   have q1329 := HeckeWeil.Money.payLeft _ _ _ q1311 _ (HeckeWeil.Money.payLeft _ _ _ q1263 _ q1328)
   have q1330 := HeckeWeil.Money.payLeaf 94376755200000 94376755200000 q312
   have q1331 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 362987520 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))) _ q1330
   have q1332 := HeckeWeil.Money.payRight _ _ _ q1309 _ (HeckeWeil.Money.payRight _ _ _ q1296 _ q1331)
   let q1333 := q1282 + (q362 + (HeckeWeil.Money.scale 2716908004 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427)) + q1263
   let q1335 := HeckeWeil.Money.scale 188753510400000 q312
   let q1336 := q1335 + (HeckeWeil.Money.scale 362987520 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))
   have q1337 := HeckeWeil.Money.payLeft _ _ _ q1336 _ (@HeckeWeil.Money.payRight 36298752 _ _ q889 q773 (@HeckeWeil.Money.payLeft 36298752 q982 q1239 q1295 q773 (@HeckeWeil.Money.payLeaf 0 36298752 q773)))
   have q1338 := HeckeWeil.Money.payRight _ _ _ q1333 _ (HeckeWeil.Money.payRight _ _ _ q1309 _ q1337)
   have q1339 := HeckeWeil.Money.payLeaf 2716908004 36298752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1340 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q1339)
   have q1341 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (HeckeWeil.Money.payRight _ _ _ q1282 _ q1340)
   let q1342 := q982 + q1295
   have q1343 := HeckeWeil.Money.payLeft _ _ _ (q1309 + (q889 + q1342 + q1336)) _ q1341
   have q1344 := HeckeWeil.Money.payRight _ _ _ q1309 _ (@HeckeWeil.Money.payLeft 36298752 _ _ q1336 q772 (@HeckeWeil.Money.payLeft 36298752 q889 q1238 q1342 q772 (@HeckeWeil.Money.payLeaf 0 36298752 q772)))
   let q1345 := q362 + (HeckeWeil.Money.scale 2753206756 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427)
   let q1346 := q1282 + q1345
   have q1347 := HeckeWeil.Money.payRight _ _ _ (q1346 + q1263) _ q1344
   have q1349 := HeckeWeil.Money.payRight _ _ _ q1346 _ (@HeckeWeil.Money.payRight 18149376 _ q1224 q1262 q775 (@HeckeWeil.Money.payLeft 18149376 q994 q1222 _ q775 (@HeckeWeil.Money.payLeaf 0 18149376 q775)))
   let q1350 := q1238 + q1342
   let q1351 := q1350 + q1336
   let q1352 := q1309 + q1351
   have q1353 := HeckeWeil.Money.payRight _ _ _ q1262 _ (@HeckeWeil.Money.payRight 18149376 _ _ q994 q776 (@HeckeWeil.Money.payLeft 18149376 _ _ q1223 q776 (@HeckeWeil.Money.payLeaf 36298752 18149376 q776)))
   have q1354 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (HeckeWeil.Money.payRight _ _ _ q1346 _ q1353)
   have q1355 := HeckeWeil.Money.payRight _ _ _ q1262 _ (@HeckeWeil.Money.payRight 18149376 _ _ q994 q776 (@HeckeWeil.Money.payLeft 18149376 _ _ q1223 q776 (@HeckeWeil.Money.payLeaf 54448128 18149376 q776)))
   have q1356 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (HeckeWeil.Money.payRight _ _ _ q1346 _ q1355)
   have q1360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 72597504 q776) _ (HeckeWeil.Money.payLeaf 0 18149376 q778)
   have q1361 := HeckeWeil.Money.payRight _ _ _ q1262 _ (HeckeWeil.Money.payRight _ _ _ q994 _ q1360)
   have q1362 := HeckeWeil.Money.payLeft _ _ _ q1352 _ (HeckeWeil.Money.payRight _ _ _ q1346 _ q1361)
   have q1363 := HeckeWeil.Money.payLeft _ _ _ q1351 _ (@HeckeWeil.Money.payLeft 18149376 _ _ q1275 q779 (@HeckeWeil.Money.payLeft 18149376 q1232 _ q1308 q779 (@HeckeWeil.Money.payLeaf 18149376 18149376 q779)))
   let q1364 := HeckeWeil.Money.scale 72597504 q776 + q1006
   have q1365 := HeckeWeil.Money.payRight _ _ _ (q1346 + (q1262 + (q994 + q1364))) _ q1363
   have q1366 := HeckeWeil.Money.payRight _ _ _ q1346 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1262 q775 (@HeckeWeil.Money.payLeft 18149376 q994 q1222 q1364 q775 (@HeckeWeil.Money.payLeaf 0 18149376 q775)))
   let q1367 := HeckeWeil.Money.scale 36298752 q779
   have q1368 := HeckeWeil.Money.payLeft _ _ _ (q1367 + q1308 + q1275 + q1351) _ q1366
   have q1370 := HeckeWeil.Money.payLeft _ _ _ q1275 _ (@HeckeWeil.Money.payRight 18149376 _ q1308 q1367 q762 (@HeckeWeil.Money.payLeft 18149376 q1021 q1233 _ q762 (@HeckeWeil.Money.payLeaf 0 18149376 q762)))
   let q1371 := q1346 + (q1262 + (q1222 + q1364))
   have q1372 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payLeft _ _ _ q1351 _ q1370)
   have q1373 := HeckeWeil.Money.payLeft _ _ _ q1351 _ (@HeckeWeil.Money.payLeft 18149376 _ _ q1275 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1367 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1021 _ q1300)))
   let q1374 := q1021 + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0))
   let q1375 := q1367 + q1374 + q1275
   let q1376 := q1375 + q1351
   have q1377 := HeckeWeil.Money.payLeft _ _ _ q1376 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1346 q778 (@HeckeWeil.Money.payRight 18149376 _ _ q1262 q778 (@HeckeWeil.Money.payRight 18149376 q1364 _ q1222 q778 q1360)))
   have q1378 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1371 _ q1373) q1377
   let q1380 := q1262 + (q1222 + (HeckeWeil.Money.scale 72597504 q776 + q1223))
   have q1381 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (@HeckeWeil.Money.payLeft 556718713 _ q1282 q1345 _ (@HeckeWeil.Money.payLeft 556718713 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 556718713 _)))
   let q1382 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4864032768000 q284
   let q1383 := q1382 + q1345 + q1380 + q1376
   have q1384 := HeckeWeil.Money.payScale 80323 6931 q1383 (q1346 + q1380 + q1376) 1 (HeckeWeil.Money.payLeft _ _ _ q1376 _ q1381)
   have q1385 := HeckeWeil.Money.payLeaf 2753206756 803230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1386 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q1385)
   have q1387 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (HeckeWeil.Money.payRight _ _ _ q1382 _ q1386)
   let q1388 := q1382 + (q362 + (HeckeWeil.Money.scale 3556436756 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427)) + q1380
   let q1389 := q1388 + q1376
   have q1390 := HeckeWeil.Money.payScale 80323 10000 q1383 q1389 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1376 _ q1387)
   have q1393 := HeckeWeil.Money.payRight _ _ _ q1388 _ (@HeckeWeil.Money.payRight 181493760 _ q1351 q1375 _ (@HeckeWeil.Money.payRight 181493760 _ q1336 q1350 _ (@HeckeWeil.Money.payRight 181493760 _ _ q1335 _ q1306)))
   let q1394 := q1375 + (q1350 + (q1335 + (HeckeWeil.Money.scale 181493760 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0)))))
   let q1395 := q1388 + q1394
   have q1396 := HeckeWeil.Money.payScale 44310 4096 q1395 q1389 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1393
   have q1397 := HeckeWeil.Money.payLeaf 3556436756 842864820 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1398 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q1397)
   have q1399 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (HeckeWeil.Money.payRight _ _ _ q1382 _ q1398)
   let q1400 := HeckeWeil.Money.scale 4399301576 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q427
   let q1401 := q1382 + (q362 + q1400) + q1380
   have q1402 := HeckeWeil.Money.payScale 44310 19022 q1395 (q1401 + q1394) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1394 _ q1399)
   have q1404 := HeckeWeil.Money.payRight _ _ _ q1401 _ (@HeckeWeil.Money.payRight 94376755200000 _ _ q1375 q312 (@HeckeWeil.Money.payRight 94376755200000 q1243 _ q1350 q312
     (@HeckeWeil.Money.payLeft 94376755200000 q1242 q1335 _ q312 q1330)))
   have q1405 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (@HeckeWeil.Money.payRight 94376755200000 _ _ q1382 q287 (@HeckeWeil.Money.payLeft 94376755200000 q362 q1227 q1400 q287 (@HeckeWeil.Money.payLeaf 0 94376755200000 q287)))
   have q1406 := HeckeWeil.Money.payLeft _ _ _ (q1375 + (q1350 + q1243)) _ q1405
   have q1408 := HeckeWeil.Money.payLeft _ _ _ q1243 _ (@HeckeWeil.Money.payRight 943767552000 _ q1342 q1238 q304 (@HeckeWeil.Money.payRight 943767552000 q1240 q1295 q982 q304 (@HeckeWeil.Money.payLeaf 943767552000 943767552000 q304)))
   let q1409 := q1227 + q1400
   have q1410 := HeckeWeil.Money.payRight _ _ _ (q1382 + q1409 + q1380) _ (HeckeWeil.Money.payRight _ _ _ q1375 _ q1408)
   have q1411 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (@HeckeWeil.Money.payLeft 943767552000 q1382 _ q1409 q284 (@HeckeWeil.Money.payRight 943767552000 _ _ _ q284 (@HeckeWeil.Money.payLeaf 4864032768000 943767552000 q284)))
   let q1412 := q1375 + (q1238 + (q982 + q1240) + q1243)
   have q1415 := HeckeWeil.Money.payRight _ _ _ q1262 _ (@HeckeWeil.Money.payRight 36298752 _ _ q1222 q776 (@HeckeWeil.Money.payLeft 36298752 _ _ q1223 q776 (@HeckeWeil.Money.payLeaf 36298752 36298752 q776)))
   let q1416 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 5807800320000 q284
   let q1417 := q1416 + q1409
   have q1418 := HeckeWeil.Money.payLeft _ _ _ q1412 _ (HeckeWeil.Money.payRight _ _ _ q1417 _ q1415)
   have q1419 := HeckeWeil.Money.payLeft _ _ _ q1243 _ (@HeckeWeil.Money.payRight 36298752 _ q1241 q1238 q773 (@HeckeWeil.Money.payLeft 36298752 q982 q1239 q1240 q773 (@HeckeWeil.Money.payLeaf 0 36298752 q773)))
   have q1420 := HeckeWeil.Money.payRight _ _ _ (q1417 + q1263) _ (HeckeWeil.Money.payRight _ _ _ q1375 _ q1419)
   have q1422 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (@HeckeWeil.Money.payRight 94376755200000 q1409 _ q1416 q291 (@HeckeWeil.Money.payRight 94376755200000 q1400 _ q1227 q291 (@HeckeWeil.Money.payRight 94376755200000 q427 q1228 _ q291
     (HeckeWeil.Money.payLeaf 0 94376755200000 q291))))
   have q1423 := HeckeWeil.Money.payLeft _ _ _ (q1375 + q1244) _ q1422
   have q1425 := HeckeWeil.Money.payLeft _ _ _ q1244 _ (@HeckeWeil.Money.payLeft 18149376 _ _ q1275 q779 (@HeckeWeil.Money.payLeft 18149376 q1232 q1367 q1374 q779 (@HeckeWeil.Money.payLeaf 18149376 18149376 q779)))
   let q1426 := q1416 + (q1227 + (HeckeWeil.Money.scale 4399301576 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1228)) + q1263
   have q1427 := HeckeWeil.Money.payLeaf 4399301576 36298752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1428 := HeckeWeil.Money.payRight _ _ _ q1227 _ (HeckeWeil.Money.payLeft _ _ _ q1228 _ q1427)
   have q1429 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (HeckeWeil.Money.payRight _ _ _ q1416 _ q1428)
   let q1430 := q1232 + q1374
   let q1431 := q1430 + q1275 + q1244
   let q1432 := q1416 + (q1227 + (HeckeWeil.Money.scale 4435600328 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1228))
   have q1433 := HeckeWeil.Money.payScale 18149376 2 (q1426 + q1431) (q1432 + q1263 + q1431) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1431 _ q1429)
   have q1434 := HeckeWeil.Money.payRight _ _ _ q1432 _ (@HeckeWeil.Money.payLeft 18149376 q1262 _ q1224 q771 (@HeckeWeil.Money.payRight 18149376 q1261 _ _ q771 (@HeckeWeil.Money.payRight 18149376 _ _ _ q771
     (HeckeWeil.Money.payLeaf 0 18149376 q771))))
   have q1435 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1433 (HeckeWeil.Money.payLeft _ _ _ q1431 _ q1434)
   have q1438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36298752 q267) _ (HeckeWeil.Money.payLeaf 0 18149376 q297)
   have q1439 := HeckeWeil.Money.payRight _ _ _ q1430 _ (HeckeWeil.Money.payRight _ _ _ q1235 _ q1438)
   let q1440 := q1432 + q1225
   have q1441 := HeckeWeil.Money.payRight _ _ _ q1440 _ (HeckeWeil.Money.payLeft _ _ _ q1244 _ q1439)
   have q1442 := HeckeWeil.Money.payLeaf 4435600328 18149376 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1443 := HeckeWeil.Money.payRight _ _ _ q1227 _ (HeckeWeil.Money.payLeft _ _ _ q1228 _ q1442)
   have q1444 := HeckeWeil.Money.payLeft _ _ _ q1225 _ (HeckeWeil.Money.payRight _ _ _ q1416 _ q1443)
   let q1445 := q1235 + (HeckeWeil.Money.scale 36298752 q267 + q1129)
   let q1446 := q1430 + q1445 + q1244
   let q1447 := q1416 + (q1227 + (HeckeWeil.Money.scale 4453749704 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1228)) + q1225
   have q1448 := HeckeWeil.Money.payScale 18149376 1 (q1440 + q1446) (q1447 + q1446) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1446 _ q1444)
   have q1449 := HeckeWeil.Money.payLeft _ _ _ q1445 _ (@HeckeWeil.Money.payRight 18149376 q1374 _ q1232 q762 (@HeckeWeil.Money.payLeft 18149376 q1021 q1233 _ q762 (@HeckeWeil.Money.payLeaf 0 18149376 q762)))
   have q1450 := HeckeWeil.Money.payRight _ _ _ q1447 _ (HeckeWeil.Money.payLeft _ _ _ q1244 _ q1449)
   have q1452 := HeckeWeil.Money.payRight _ _ _ q1234 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1235 q267 (@HeckeWeil.Money.payLeft 18149376 _ _ q1129 q267 (@HeckeWeil.Money.payLeaf 18149376 18149376 q267)))
   have q1453 := HeckeWeil.Money.payRight _ _ _ q1447 _ (HeckeWeil.Money.payLeft _ _ _ q1244 _ q1452)
   have q1454 := HeckeWeil.Money.payLeft _ _ _ q1244 _ (@HeckeWeil.Money.payRight 18149376 _ _ q1234 q297 (@HeckeWeil.Money.payRight 18149376 _ q1237 q1235 q297 (@HeckeWeil.Money.payRight 18149376 q1129 q1236 _ q297
     (HeckeWeil.Money.payLeaf 0 18149376 q297))))
   have q1456 := HeckeWeil.Money.payRight _ _ _ q1416 _ (@HeckeWeil.Money.payRight 2226874852 q1229 _ q1227 _ (@HeckeWeil.Money.payLeft 2226874852 _ _ q1228 _ (@HeckeWeil.Money.payLeaf 2226874852 2226874852 _)))
   have q1457 := HeckeWeil.Money.payLeft _ _ _ q1245 _ (HeckeWeil.Money.payLeft _ _ _ q1225 _ q1456)
   have q1458 := HeckeWeil.Money.payScale 556718713 4 (q1416 + q1230 + q1225 + q1245) (q1447 + q1245) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1457
   have q1459 := HeckeWeil.Money.payLeft _ _ _ q1225 _ (@HeckeWeil.Money.payLeft 556718713 q1416 _ q1230 _ (@HeckeWeil.Money.payLeft 556718713 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 556718713 _)))
   have q1465 := fun (q1198 : q770 = HeckeWeil.Money.scale 320000 q284) (q1199 : q771 = -q770) (q1200 : q265 = HeckeWeil.Money.scale 88000 q284) (q1201 : q267 = -q265) (q1202 : q772 = HeckeWeil.Money.scale 90000 q284) (q1203 : q304 = q617)
     (q1204 : Real.log 1 = 0) (q1205 : Real.log (HeckeWeil.Money.NormLemma.qp 12799999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0))
     (q1206 : Real.log (HeckeWeil.Money.NormLemma.qp 134217727 0) = HeckeWeil.Money.scale 27 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1207 : q312 = q291) (q1208 : q773 = q774) (q1209 : q775 = q777) (q1210 : q778 = q780)
     (q1211 : q762 = q781) (q1212 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1213 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1214 : q312 ≤ q287) (q1215 : q304 ≤ q284) (q1216 : q776 ≤ q773) (q1217 : 0 < q291) (q1218 : q779 < q782)
     (q1219 : q297 < q763) (q1220 : q267 < q297) => have q1251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1247 (HeckeWeil.Money.payLeft _ _ _ q1245 _ q1250) (HeckeWeil.Money.flipEq _ _ q1198) :); have q1259 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1245 _ q1254) q1258 (HeckeWeil.Money.weakenEq _ _ q1199) :); have q1270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1264 _ q1260) q1269 (HeckeWeil.Money.weakenEq _ _ q1200) :);
     have q1271 := (HeckeWeil.Money.stepLL _ _ _ q1251 (HeckeWeil.Money.stepLL _ _ _ q1259 q1270) :); have q1274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 18149376 _ _ q265
     (@HeckeWeil.Money.payRight 18149376 q1267 q1245 q1268 q265 q1260)) q1273 (HeckeWeil.Money.flipEq _ _ q1201) :); have q1285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1268 _ q1277) q1284
     (HeckeWeil.Money.weakenEq _ _ q1202) :); have q1292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1289 q1291 (HeckeWeil.Money.flipEq _ _ q1203) :); have q1293 := (HeckeWeil.Money.stepLL _ _ _ q1274
     (HeckeWeil.Money.stepLL _ _ _ q1285 q1292) :); have q1299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1298 (@HeckeWeil.Money.payZero 18149376 _) (HeckeWeil.Money.weakenEq _ _ q1204) :); have q1318 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1304 _ q1302) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1313 q1317) (@HeckeWeil.Money.weakenEq _ _ q1205) :); have q1325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1317 q1324
     (@HeckeWeil.Money.weakenEq _ _ q1206) :); have q1326 := (HeckeWeil.Money.stepLL _ _ _ q1299 (HeckeWeil.Money.stepLL _ _ _ q1318 q1325) :); have q1334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1329
     (HeckeWeil.Money.payRight _ _ _ q1333 _ q1332) (HeckeWeil.Money.flipEq _ _ q1207) :); have q1348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1338 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1343 q1347) (HeckeWeil.Money.weakenEq _ _ q1208) :);
     have q1357 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1352 _ q1349) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1354 q1356) (HeckeWeil.Money.weakenEq _ _ q1209) :); have q1358 := (HeckeWeil.Money.stepLL _ _ _ q1334
     (HeckeWeil.Money.stepLL _ _ _ q1348 q1357) :); have q1359 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1271 q1293) (HeckeWeil.Money.stepLL _ _ _ q1326 q1358) :); have q1369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1362
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1365 q1368) (HeckeWeil.Money.weakenEq _ _ q1210) :); have q1379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1372 q1378 (HeckeWeil.Money.weakenEq _ _ q1211) :);
     have q1391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1384 q1390 q1212 :); have q1392 := (HeckeWeil.Money.stepLT _ _ _ q1369 (HeckeWeil.Money.stepLT _ _ _ q1379 q1391) :);
     have q1403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1396 q1402 q1213 :); have q1407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1404 q1406 q1214 :); have q1413 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1410
     (HeckeWeil.Money.payLeft _ _ _ q1412 _ q1411) q1215 :); have q1414 := (HeckeWeil.Money.stepLL _ _ _ q1403 (HeckeWeil.Money.stepLL _ _ _ q1407 q1413) :); have q1421 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1418 q1420 q1216 :);
     have q1424 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 94376755200000 _) q1423 q1217 :); have q1436 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1426 _ q1425) q1435 q1218 :);
     have q1437 := (HeckeWeil.Money.stepLT _ _ _ q1421 (HeckeWeil.Money.stepTT _ _ _ q1424 q1436) :); have q1451 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1441 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1448 q1450) q1219 :);
     have q1455 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1453 (HeckeWeil.Money.payRight _ _ _ q1447 _ q1454) q1220 :); have q1464 := (fun (q1221 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1460 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1458 (HeckeWeil.Money.payLeft _ _ _ q1245 _ q1459) q1221 :); have q1461 := (HeckeWeil.Money.stepTT _ _ _ q1451 (HeckeWeil.Money.stepTT _ _ _ q1455 q1460) :);
     have q1462 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1392 q1414) (HeckeWeil.Money.stepTT _ _ _ q1437 q1461) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1359 q1462) :) :);
     (HeckeWeil.Money.refuteLt _ _ q1464 :)
   have q1466 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q204) (HeckeWeil.Money.DB.evenPos _ 88000 q571)
   let q1468 := HeckeWeil.Money.scale 1 q274
   let q1469 := HeckeWeil.Money.scale 12800000000000000000000 q273
   let q1473 := HeckeWeil.Money.scale 0 q273
   let q1474 := HeckeWeil.Money.scale 1 q275
   let q1475 := HeckeWeil.Money.scale 1 q205 + q1474
   let q1476 := q1473 + q1468 + q1475
   have q1477 := HeckeWeil.Money.payScale 1 12800000000000000000000 q1476 (q1469 + q1468 + q1475) q273 (@HeckeWeil.Money.payLeft 12800000000000000000000 _ _ _ q273 (@HeckeWeil.Money.payLeft 12800000000000000000000 _ q1469 q1468 q273
     (@HeckeWeil.Money.payLeaf 0 12800000000000000000000 q273)))
   have q1478 := HeckeWeil.Money.payScale 1 1 q1476 (q1473 + q747 + q1475) q274 (@HeckeWeil.Money.payLeft 1 _ _ q1475 q274 (@HeckeWeil.Money.payRight 1 q1468 q747 q1473 q274 (@HeckeWeil.Money.payLeaf 1 1 q274)))
   have q1480 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q274 (@HeckeWeil.Money.payRight 1 q1468 q747 q1473 q274 (@HeckeWeil.Money.payLeaf 1 1 q274))) (@HeckeWeil.Money.payRight 1 _ q1475 _ q205
     (@HeckeWeil.Money.payLeft 1 _ _ q1474 q205 (@HeckeWeil.Money.payLeaf 0 1 q205)))
   have q1482 := HeckeWeil.Money.payZero 12800000000000000000000 (q1473 + q1468 + (HeckeWeil.Money.scale 0 q205 + HeckeWeil.Money.scale 2 q275))
   have q1483 := HeckeWeil.Money.payLeaf 0 12800000000000000000000 q273
   have q1484 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q205 + HeckeWeil.Money.scale 2 q275) _ (HeckeWeil.Money.payLeft _ _ _ q1468 _ q1483)
   have q1486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q205) _ (HeckeWeil.Money.payLeaf 1 1 q275)
   have q1487 := HeckeWeil.Money.payRight _ _ _ (q1469 + q1468) _ q1486
   have q1488 := HeckeWeil.Money.payLeft _ _ _ q1474 _ (HeckeWeil.Money.payLeaf 0 1 q205)
   have q1489 := HeckeWeil.Money.payRight _ _ _ (q1469 + q1468) _ q1488
   have q1493 := fun (q1467 : q1468 = q1469) (q1470 : q275 = q275) (q1471 : 0 < q273) => have q1479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1477 q1478 (HeckeWeil.Money.flipEq _ _ q1467) :);
     have q1481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1480 (@HeckeWeil.Money.payRight 1 _ _ _ q275 (@HeckeWeil.Money.payRight 1 q1474 _ _ q275 (@HeckeWeil.Money.payLeaf 1 1 q275))) (HeckeWeil.Money.flipEq _ _ q1470) :);
     have q1485 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1482 q1484 q1471 :); have q1492 := (fun (q1472 : q275 ≤ q205) => have q1490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1487 q1489 q1472 :); have q1491 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1479 q1481) (HeckeWeil.Money.stepTL _ _ _ q1485 q1490) :); (HeckeWeil.Money.crash _ q1491 :) :); (HeckeWeil.Money.refuteLe _ _ q1492 :)
   have q1494 := HeckeWeil.Money.DB.mulScale 12799999999999999999999 0 q273
   have q1495 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q269) (HeckeWeil.Money.DB.evenNN (P u) 160000)
   have q1496 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q269) (HeckeWeil.Money.DB.evenPos _ 320000 q571)
   have q1497 := HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.DB.addNN _ _ q1495 q1495) q1496
   have q1498 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q1499 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
   have q1500 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q1498 q1499)
   have q1501 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q1500
   have q1502 := HeckeWeil.Money.NormLemma.tr _ _ _ q1501 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
   have q1503 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q1502
   have q1504 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1503 (HeckeWeil.Money.NormLemma.rr q214)
   have q1505 := HeckeWeil.Money.Translate.yes _ _ q1504 (@And.left _ _ (@rows_boundsV u))
   have q1506 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q571) q1505
   have q1507 := HeckeWeil.Money.DB.mulPP _ _ q1497 (HeckeWeil.Money.DB.mulPP _ _ q1506 q1506)
   have q1508 := HeckeWeil.Money.protectCut _ q1493 q1494 (HeckeWeil.Money.NormLemma.rr q275) q1507
   have q1509 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q205) _ _ _ (HeckeWeil.Money.Bridge.right q275) q1466 q1508
   have q1510 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q270) 2
   have q1515 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q272) _ (HeckeWeil.Money.payLeaf 0 1 q271)
   have q1516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q270) _ q1515
   have q1517 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q271 + HeckeWeil.Money.scale 1 q272) _ (HeckeWeil.Money.payLeaf 4 1 q270)
   have q1518 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q271 + HeckeWeil.Money.scale 1 q272) _ (HeckeWeil.Money.payLeaf 5 1 q270)
   have q1521 := HeckeWeil.Money.payScale 1 4 (HeckeWeil.Money.scale 4 q270 + (HeckeWeil.Money.scale 1 q271 + HeckeWeil.Money.scale 0 q272)) (HeckeWeil.Money.scale 8 q270 + (HeckeWeil.Money.scale 1 q271 + HeckeWeil.Money.scale 0 q272)) q270
     (@HeckeWeil.Money.payLeft 4 _ _ _ q270 (@HeckeWeil.Money.payLeaf 4 4 q270))
   have q1522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q271) _ (HeckeWeil.Money.payLeaf 0 1 q272)
   have q1523 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q270) _ q1522
   have q1528 := fun (q1511 : q271 = q271) (q1512 : q272 = q272) (q1513 : 0 < q270) => have q1519 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1516 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1517 q1518) (HeckeWeil.Money.weakenEq _ _ q1511) :);
     have q1520 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q272 (@HeckeWeil.Money.payRight 1 _ _ _ q272 (@HeckeWeil.Money.payLeaf 0 1 q272))) (@HeckeWeil.Money.payPlus 1 _ _ _ q271 q270
     (@HeckeWeil.Money.payRight 1 _ _ _ q271 (@HeckeWeil.Money.payLeft 1 _ _ _ q271 (HeckeWeil.Money.payLeaf 0 1 q271))) (@HeckeWeil.Money.payLeft 1 _ _ _ q270 (@HeckeWeil.Money.payLeaf 6 1 q270))) (HeckeWeil.Money.weakenEq _ _ q1512) :);
     have q1527 := (fun (q1514 : HeckeWeil.Money.scale 4 q270 ≤ q272) => have q1524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1521 q1523 q1514 :); have q1525 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q270
     (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ q270 (@HeckeWeil.Money.payLeaf 7 1 q270)) q1513) q1524 :); have q1526 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1519 q1520) q1525 :);
     (HeckeWeil.Money.crash _ q1526 :) :); (HeckeWeil.Money.refuteLe _ _ q1527 :)
   have q1529 := HeckeWeil.Money.protectCut _ q1528 (HeckeWeil.Money.NormLemma.rr q271) (HeckeWeil.Money.NormLemma.rr q272) q1496
   have q1530 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q272) _ (HeckeWeil.Money.scale 4 q270) _ q1510 q1497 q1529
   have q1531 := HeckeWeil.Money.DB.scaleSame 12799999999999999999999 0 q273
   have q1532 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q1531 q1507)
   have q1533 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1506 q1506)
   have q1534 := HeckeWeil.Money.DB.logPosLe _ _ q1506 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q214 _ q214 _ (HeckeWeil.Money.NormLemma.rr q214) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (HeckeWeil.Money.NormLemma.qp_nat 1) q1503)) (@And.right _ _ (@rows_boundsV u)))
   have q1535 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 (P u ^ 90000 :)) (HeckeWeil.Money.DB.evenPos _ 90000 q571)
   have q1536 := HeckeWeil.Money.LogConst.splitLog 134217727 1 27 0 rfl
   have q1537 := HeckeWeil.Money.LogConst.splitLog 12799999999999999999999 24 10 134217727 rfl
   have q1538 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1539 := HeckeWeil.Money.protectCut _ q1197 (HeckeWeil.Money.protectCut _ q1465) q727 q675 q600 q1509 q1530 q525 (HeckeWeil.Money.DB.mulPP _ _ q517 q524) q1532 (HeckeWeil.Money.DB.mulLogP _ _ q1507) q1533 q1534
     (HeckeWeil.Money.DB.mulLogP _ _ q1535) q565 q554 (HeckeWeil.Money.DB.rpLog _ _ _ q430 q431) (@HeckeWeil.Money.DB.logPosLe _ q290
     (@Real.exp_pos _) q523) q540 q1536 q1537 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q1538 (HeckeWeil.Money.DB.powLog q286 100) (HeckeWeil.Money.DB.powLog (P u) 90000)
     (Real.log_inv q204) (HeckeWeil.Money.DB.powLog (P u) 88000) (Real.log_inv q269) (HeckeWeil.Money.DB.powLog (P u) 320000) HeckeWeil.Money.DB.onePos
   have q1544 := HeckeWeil.Money.payRight _ _ _ q735 _ (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ q577 q279 _ (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q576 _
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 45555636369107320078668860067167074736823861248 _)))
   have q1545 := HeckeWeil.Money.payLeaf 1314357656350470862050457589935576305159372800000000000000000000000000000000000000000000000000000000313658311111476366519721199262225929463232724992 91111272738214640157337720134334149473647722496
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q1545)
   let q1547 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 (Real.log 1) + q576 + q279
   have q1548 := HeckeWeil.Money.payLeft _ _ _ q1547 _ (HeckeWeil.Money.payRight _ _ _ q729 _ q1546)
   let q1549 := q729 + (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1314357656350470862050457589935576305159372800000000000000000000000000000000000000000000000000000000404769583849691006677058919396560078936880447488
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q292)) + q1547
   have q1550 := HeckeWeil.Money.payScale 45555636369107320078668860067167074736823861248 2 (q735 + q1547 + q733) (q1549 + q733) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q733 _ q1548)
   have q1551 := HeckeWeil.Money.payLeft _ _ _ q320 _ (@HeckeWeil.Money.payRight 45555636369107320078668860067167074736823861248 _ q316 q313 _ (@HeckeWeil.Money.payLeft 45555636369107320078668860067167074736823861248 _ _ q315 _
     (@HeckeWeil.Money.payLeaf 0 45555636369107320078668860067167074736823861248 _)))
   have q1552 := HeckeWeil.Money.payRight _ _ _ q1549 _ (HeckeWeil.Money.payRight _ _ _ q311 _ q1551)
   let q1557 := HeckeWeil.Money.scale 17724 q297
   let q1558 := HeckeWeil.Money.scale 17724 q267 + q1557
   let q1559 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1558
   have q1560 := HeckeWeil.Money.payScale 1 6931 q1559 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1558) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have q1561 := HeckeWeil.Money.payScale 1 10000 q1559 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1558) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 10000 _ _ q1558 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
   have q1563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 17724 q352 _ q1557 q267
     (@HeckeWeil.Money.payLeaf 0 17724 q267))
   have q1564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 17724 q1557 _ q352 q297
     (@HeckeWeil.Money.payLeaf 17724 17724 q297))
   let q1566 := q352 + HeckeWeil.Money.scale 35448 q297
   have q1567 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1566) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q1566) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 27724 _ _ _ _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 27724 _)))
   let q1569 := q352 + q1557
   have q1570 := HeckeWeil.Money.payScale 17724 1 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1569) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q1569) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 17724 _)))
   have q1571 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1570 (@HeckeWeil.Money.payRight 17724 q1569 q1558 _ q267 (@HeckeWeil.Money.payLeft 17724 q352 _ q1557 q267 (@HeckeWeil.Money.payLeaf 0 17724 q267)))
   have q1575 := fun (q1553 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1554 : q267 < q297) (q1555 : q297 ≤ HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q267) => have q1562 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1560 q1561 q1553 :); have q1565 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1563 q1564 q1554 :);
     have q1572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ q1566 _ q297 (@HeckeWeil.Money.payRight 17724 q1557 _ q352 q297 (@HeckeWeil.Money.payLeaf 17724 17724 q297))) q1571 q1555 :); have q1574 := (fun
     (q1556 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1568 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1567 (@HeckeWeil.Money.payLeft 6931 _ _ q1566 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 6931 _))) q1556 :); have q1573 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1562 q1565) (HeckeWeil.Money.stepTL _ _ _ q1568 q1572) :); (HeckeWeil.Money.crash _ q1573 :) :);
     (HeckeWeil.Money.refuteLt _ _ q1574 :)
   have q1579 := HeckeWeil.Money.payLeaf 657178828175235431025228794967788152579686400000000000000000000000000000000000000000000000000000000339051701032167463574536039899781263678911807488 657178828175235431025228794967788152579686400000000000000000000000000000000000000000000000000000000065717882817523543102522879496778815257968640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1580 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45555636369107320078668860067167074736823861248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q292 _ q1579)
   have q1581 := HeckeWeil.Money.payLeft _ _ _ q1547 _ (HeckeWeil.Money.payRight _ _ _ q729 _ q1580)
   let q1582 := q729 + q294 + q1547 + q322
   have q1583 := HeckeWeil.Money.payScale 65717882817523543102522879496778815257968640000000000000000000000000000000000000000000000000000000006571788281752354310252287949677881525796864 10000 q1582 (q1549 + q322) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q322 _ q1581)
   have q1584 := HeckeWeil.Money.payLeft _ _ _ q1547 _
     (@HeckeWeil.Money.payLeft 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 q729 _ q294 _
     (@HeckeWeil.Money.payLeft 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 _ _ q289 _
     (@HeckeWeil.Money.payLeaf 0 455556363691073200786688600671670747368238612480000000000000000000000000000000000000000000000000000045555636369107320078668860067167074736823861248 _)))
   have q1585 := HeckeWeil.Money.payScale 65717882817523543102522879496778815257968640000000000000000000000000000000000000000000000000000000006571788281752354310252287949677881525796864 6932 q1582 (q295 + q1547 + q322) 1
     (HeckeWeil.Money.payLeft _ _ _ q322 _ q1584)
   have q1586 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1583 q1585 HeckeWeil.Money.LogConst.upper
   have q1590 := fun (q263 : ¬q264 ≤ tolV u) => have q480 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q479 q263) :); have q481 := (HeckeWeil.Money.protectCut _ q448 (HeckeWeil.Money.stepLT _ _ _ q449 q480) :);
     have q482 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q481) :); have q491 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q490
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q440 q429 _ q277 (HeckeWeil.Money.payRight _ _ _ q428 _ q434))
     (@HeckeWeil.Money.weakenEq _ q277 (@HeckeWeil.Money.DB.sqrtLog q276 (@HeckeWeil.Money.relax _ q276 q481))) :); have q492 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q438 q443 q482) q491 :);
     have q493 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q419 q433) q492 :); have q494 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q347 q383) (HeckeWeil.Money.stepLL _ _ _ q410 q493) :);
     have q573 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q560 _ q570)
     (@HeckeWeil.Money.payRight 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q560 _ _ q300
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 _ _ q548 q300
     (@HeckeWeil.Money.payLeft 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999851984378931052621553842053894864662594431483904 q487 q489 q310 q300 q485)))
     (HeckeWeil.Money.DB.logPosLt _ _ q572 q480) :); have q574 := (HeckeWeil.Money.stepLT _ _ _ q555 (HeckeWeil.Money.stepLT _ _ _ q566 q573) :); have q575 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q526 q546) q574 :);
     have q1540 := (HeckeWeil.Money.protectCut _ q768 q1539 (HeckeWeil.Money.protectCut _ q744 q481) :); have q1541 := (HeckeWeil.Money.protectCut _ q760 (HeckeWeil.Money.NormLemma.rr q275) q1540 :);
     have q1542 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q275) _ q749 _ q738 (HeckeWeil.Money.protectCut _ q744 q481) q1541 :); have q1543 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 _ q604 _ q297
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q311 q580 q586 q297
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999925992189465526310776921026947432331297215741952 q303 q489 q310 q297 q441)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q736 q737) q1542 :); have q1576 := (HeckeWeil.Money.protectCut _ q1575 HeckeWeil.Money.LogConst.lower q1509 q1542 :); have q1577 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1189 2) HeckeWeil.Money.DB.onePos q1576 :);
     have q1578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q1544) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1550 q1552) q1577 :); have q1587 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q728 q1543) (HeckeWeil.Money.stepLT _ _ _ q1578 q1586) :); have q1588 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q582 q677) q1587 :); have q1589 := (HeckeWeil.Money.stepLT _ _ _ q494
     (HeckeWeil.Money.stepTT _ _ _ q575 q1588) :); (HeckeWeil.Money.crash _ q1589 :)
   have q1591 := Eq.mpr (_root_.id q262) (Classical.byContradiction q1590)
   exact LE.le.trans q260 q1591)

omit hβ in
set_option maxHeartbeats 4000000 in
lemma comparator_foilV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    ComparatorV t J W l Y (c.foilV m l) where
  symm := c.symmetric_foilV hm l
  motion := c.movement_foilV hm J l W
  close := (dist_triangle ..).trans ((add_le_add (c.dist_foilV hm l)
    ((dist_clip_le ..).trans hy)).trans (by (first
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                let q3 := seedErrV u + 4 * seedErrV u
                                                let q4 := Real.log (Nat.cast (Param.r u.base))
                                                let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                let q6 := q5 ^ HeckeWeil.Money.NormLemma.qp 0 3
                                                let q7 := Real.log q6
                                                let q8 := q6⁻¹
                                                let q9 := Real.log q8
                                                let q10 := HeckeWeil.Money.scale 98304000 q9
                                                have q11 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeaf 98304000 98304000 q7)
                                                have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q11
                                                let q13 := Real.log q4
                                                let q14 := HeckeWeil.Money.scale 8192000 q13
                                                let q15 := Real.log q5
                                                let q16 := HeckeWeil.Money.scale 32768000 q15
                                                let q17 := q14 + q16
                                                have q18 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q17 _ q12)
                                                let q19 := q5 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                let q20 := Real.log q19
                                                let q21 := HeckeWeil.Money.scale 98304000 q20
                                                let q22 := q19⁻¹
                                                let q23 := Real.log q22
                                                let q24 := q21 + HeckeWeil.Money.scale 98304000 q23
                                                let q25 := HeckeWeil.Money.NormLemma.qp 3 0 * q22
                                                let q26 := Real.log q25
                                                let q27 := HeckeWeil.Money.scale 98304000 q26
                                                let q28 := q27 + HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                let q29 := q24 + q28
                                                let q30 : ℝ := Nat.cast u.base.t
                                                let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q30
                                                let q32 := Real.log q31
                                                let q33 := HeckeWeil.Money.scale 8192000 q32
                                                let q34 := HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q33
                                                let q35 := Real.log q30
                                                let q36 := HeckeWeil.Money.scale 8192000 q35
                                                let q37 := q36 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                let q38 := q34 + q37
                                                let q39 := q29 + q38
                                                have q40 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q18)
                                                let q41 := HeckeWeil.Money.scale 196608000 q7
                                                have q42 := HeckeWeil.Money.payRight _ _ _ q41 _ (HeckeWeil.Money.payLeaf 98304000 98304000 q9)
                                                have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q42
                                                have q44 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q17 _ q43)
                                                have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ q40 (HeckeWeil.Money.payLeft _ _ _ q39 _ q44) (@HeckeWeil.Money.flipEq q9 _ (@Real.log_inv q6))
                                                have q46 := HeckeWeil.Money.payLeft _ _ _ q38 _ (@HeckeWeil.Money.payLeft 98304000 _ q24 q28 q23 (@HeckeWeil.Money.payRight 98304000 _ _ q21 q23 (@HeckeWeil.Money.payLeaf 0 98304000 q23)))
                                                let q47 := HeckeWeil.Money.scale 196608000 q9
                                                let q48 := q41 + q47
                                                let q49 := q17 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q48)
                                                let q50 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q49
                                                let q51 := HeckeWeil.Money.scale 0 q23
                                                have q52 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payLeaf 0 98304000 q20)
                                                have q53 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q52)
                                                have q54 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q50 _ q53)
                                                have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q50 _ q46) q54 (@HeckeWeil.Money.weakenEq q23 _ (@Real.log_inv q19))
                                                have q56 := HeckeWeil.Money.payLeaf 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q56
                                                have q58 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q57
                                                let q59 := HeckeWeil.Money.scale 0 q20 + q51
                                                let q60 := q59 + q28
                                                let q61 := q60 + q38
                                                have q62 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q58)
                                                let q63 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q49
                                                let q64 := q63 + q61
                                                have q65 := HeckeWeil.Money.payScale 8192000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q64 (q50 + q61) 1 q62
                                                have q66 := HeckeWeil.Money.payLeaf 8192000 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1) _ q66
                                                have q68 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q67
                                                have q69 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q68)
                                                have q70 := HeckeWeil.Money.payScale 8192000 1 q64
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 16384000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q49 + q61)
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q69
                                                have q71 := HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q70 (@HeckeWeil.Money.flipEq _ _
                                                  (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                have q72 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                have q73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q72
                                                have q74 := HeckeWeil.Money.payRight _ _ _ q34 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q73)
                                                have q75 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q74)
                                                have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q75 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                have q77 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q45 q55) (HeckeWeil.Money.stepLL _ _ _ q71 q76)
                                                have q78 := HeckeWeil.Money.payLeaf 8192000 81920000 (Real.log 1)
                                                have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q78
                                                have q80 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q79
                                                let q81 := q34 + (q36 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                have q82 := HeckeWeil.Money.payLeft _ _ _ (q60 + q81) _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q80)
                                                have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q82 (@HeckeWeil.Money.payZero 81920000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                have q84 := HeckeWeil.Money.payLeft _ _ _ q81 _ (@HeckeWeil.Money.payRight 90112000 _ q28 q59 _ (@HeckeWeil.Money.payRight 90112000 _ _ q27 _ (@HeckeWeil.Money.payLeaf 8192000 90112000 _)))
                                                let q85 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q49
                                                have q86 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 180224000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ q86
                                                have q88 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q87
                                                let q89 := q59 + (q27 + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) + q81
                                                have q90 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q88)
                                                have q91 := HeckeWeil.Money.payScale 90112000 2 (q85 + q89)
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q49 + q89) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q90
                                                have q92 := HeckeWeil.Money.payLeaf 8192000 90112000 (Real.log 1)
                                                have q93 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q92
                                                have q94 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q93
                                                have q95 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q94)
                                                have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q85 _ q84) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q91 q95) (@HeckeWeil.Money.weakenEq _ _
                                                  (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                have q97 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q97
                                                have q99 := HeckeWeil.Money.payRight _ _ _ q34 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q98)
                                                let q100 := q27 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                let q101 := q59 + q100
                                                let q102 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q49
                                                have q103 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q99)
                                                let q104 := q101 + (q34 + (q36 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                have q105 := HeckeWeil.Money.payScale 8192000 1 (q102 + q104) (q102 + (q101 + q81)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q103
                                                have q106 := HeckeWeil.Money.payLeft _ _ _ q81 _ (@HeckeWeil.Money.payRight 8192000 q100 _ q59 _ (@HeckeWeil.Money.payRight 8192000 _ _ q27 _ (@HeckeWeil.Money.payLeaf 0 8192000 _)))
                                                have q107 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q105 (HeckeWeil.Money.payRight _ _ _ q102 _ q106)
                                                have q108 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                have q109 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q108)
                                                have q110 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q109
                                                have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ q107 (HeckeWeil.Money.payLeft _ _ _ q104 _ q110) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                have q112 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                let q113 := HeckeWeil.Money.scale 0 q35
                                                let q114 := q113 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                have q115 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q112)
                                                let q116 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q17 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q48))
                                                have q117 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q115)
                                                have q118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 8192000 q35)
                                                have q119 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q118)
                                                have q120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q117 (HeckeWeil.Money.payRight _ _ _ q116 _ q119)
                                                have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 8192000 8192000 q32)
                                                have q122 := HeckeWeil.Money.payRight _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q121)
                                                have q131 := fun (q123 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q124 : HeckeWeil.Money.scale 10000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q126 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                  (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q123 :); have q127 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                  (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) q124 :); have q130 := (fun (q125 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q128 := (HeckeWeil.Money.stepTL _ _ _ q127
                                                  (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q125) :);
                                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q126 q128) :) :); (HeckeWeil.Money.refuteLe _ _ q130 :)
                                                have q132 := HeckeWeil.Money.protectCut _ q131 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                have q134 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                have q135 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q134
                                                have q136 := HeckeWeil.Money.NormLemma.tr _ _ _ q135 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                have q137 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q136
                                                have q138 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q137) (HeckeWeil.Money.NormLemma.rr q30)
                                                have q139 := HeckeWeil.Money.Translate.yes _ _ q138 (Param.t_big u.base)
                                                have q140 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q139
                                                have q141 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q132 q140)
                                                have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payRight _ _ _ q116 _ q122) (HeckeWeil.Money.flipEq _ _ q141)
                                                have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 98304000 _ q41 q47 q7
                                                  (HeckeWeil.Money.payLeaf 98304000 98304000 q7))
                                                have q144 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q17 _ q143)
                                                let q145 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 16384000 q32
                                                let q146 := q145 + q114
                                                let q147 := q101 + q146
                                                let q148 := HeckeWeil.Money.scale 98304000 q7
                                                let q149 := q148 + q47
                                                let q150 := HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q149
                                                let q151 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q17 + q150) + q147
                                                have q152 := HeckeWeil.Money.payScale 24576000 4 q151 (q116 + q147) q7 (HeckeWeil.Money.payLeft _ _ _ q147 _ q144)
                                                have q153 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 24576000 q17 _ q150 q15
                                                  (@HeckeWeil.Money.payRight 24576000 q16 _ q14 q15 (@HeckeWeil.Money.payLeaf 32768000 24576000 q15)))
                                                let q154 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q14 + HeckeWeil.Money.scale 57344000 q15 + q150) + q147
                                                have q155 := HeckeWeil.Money.payScale 24576000 1 q151 q154 q15 (HeckeWeil.Money.payLeft _ _ _ q147 _ q153)
                                                let q158 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q30)
                                                let q161 := HeckeWeil.Money.scale 1 q5
                                                let q162 := HeckeWeil.Money.scale 100 q4
                                                let q164 := HeckeWeil.Money.scale 100 q158
                                                let q165 := HeckeWeil.Money.scale 100 q31 + q164
                                                let q166 := HeckeWeil.Money.scale 0 q4 + q161 + q165
                                                let q167 := q162 + q161
                                                have q168 := HeckeWeil.Money.payScale 1 100 q166 (q167 + q165) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 _ q162 q161 q4 (@HeckeWeil.Money.payLeaf 0 100 q4)))
                                                let q169 := HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q5
                                                have q170 := HeckeWeil.Money.payScale 1 1 q166 (q169 + q165) q5 (@HeckeWeil.Money.payLeft 1 _ _ q165 q5 (@HeckeWeil.Money.payRight 1 q161 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                have q172 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeaf 0 100 q31)
                                                let q173 := HeckeWeil.Money.scale 0 q31
                                                have q174 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payLeaf 100 100 q158)
                                                let q177 := q173 + q164
                                                have q178 := HeckeWeil.Money.payLeft _ _ _ q177 _ (@HeckeWeil.Money.payRight 1 q161 _ q162 q5 (@HeckeWeil.Money.payLeaf 1 1 q5))
                                                have q183 := fun (q156 : 0 < q31) (q157 : q158 ≤ q4) (q159 : q158 = q31) (q160 : q161 = q162) => have q171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q170 (HeckeWeil.Money.flipEq _ _ q160) :);
                                                  have q175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q169 _ q172) (HeckeWeil.Money.payRight _ _ _ q169 _ q174) (HeckeWeil.Money.flipEq _ _ q159) :);
                                                  have q176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q169 _ q174) (@HeckeWeil.Money.payLeft 100 q169 _ _ q4 (@HeckeWeil.Money.payLeft 100 _ q162 _ q4
                                                  (@HeckeWeil.Money.payLeaf 0 100 q4))) q157 :); have q182 := (fun (q163 : q5 < 0) => have q179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q178 (HeckeWeil.Money.payZero 1 (q167 + q177)) q163 :);
                                                  have q180 := (HeckeWeil.Money.stepTT _ _ _ q179 (@HeckeWeil.Money.payLt 99 _ _ _ _ q31 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 q177 q165 q167 q31 q172) q156) :);
                                                  have q181 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q171 q175) (HeckeWeil.Money.stepLT _ _ _ q176 q180) :); (HeckeWeil.Money.crash _ q181 :) :);
                                                  (HeckeWeil.Money.refuteLt _ _ q182 :)
                                                have q184 := HeckeWeil.Money.DB.rpPos _ q30 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                have q185 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                  (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q30 q30 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q30)))
                                                have q187 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q185 q186) (Param.r_eq u.base)
                                                have q188 := HeckeWeil.Money.DB.logPosLe _ _ q184 (HeckeWeil.Money.flipEq _ _ q187)
                                                have q189 := HeckeWeil.Money.NormLemma.ticomm q30 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q190 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                have q191 := HeckeWeil.Money.protectCut _ q183 (HeckeWeil.Money.DB.mulPP _ _ q132 q140) q188 (HeckeWeil.Money.DB.rpLog _ _ _ q189 q190) (HeckeWeil.Money.DB.mulScale 99 0 q4)
                                                have q192 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 3 q191)
                                                have q193 := HeckeWeil.Money.stepLL _ _ _ q142 (HeckeWeil.Money.payLe _ _ _ _ _ _ q152 q155 q192)
                                                have q194 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q83 q96) (HeckeWeil.Money.stepLL _ _ _ q111 q193)
                                                have q195 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 32768000 _ _ q150 q15
                                                  (@HeckeWeil.Money.payRight 32768000 _ _ q14 q15 (@HeckeWeil.Money.payLeaf 24576000 32768000 q15)))
                                                let q196 := HeckeWeil.Money.scale 24576000 q15
                                                let q197 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q14 + q196 + q150)
                                                let q198 := q197 + q147
                                                have q199 := HeckeWeil.Money.payScale 32768000 1 q198 q154 q15 (HeckeWeil.Money.payLeft _ _ _ q147 _ q195)
                                                let q200 := q21 + q51
                                                let q201 := q200 + q100 + q146
                                                have q202 := HeckeWeil.Money.payScale 32768000 3 q198 (q197 + q201) q20 (@HeckeWeil.Money.payRight 98304000 q147 _ q197 q20 (@HeckeWeil.Money.payLeft 98304000 q101 _ q146 q20
                                                  (@HeckeWeil.Money.payLeft 98304000 q59 _ q100 q20 q52)))
                                                have q203 := HeckeWeil.Money.payLe _ _ _ _ _ _ q199 q202 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q5 0 2 q191))
                                                let q204 := HeckeWeil.Money.scale 0 q13
                                                have q205 := HeckeWeil.Money.payRight _ _ _ (q204 + q196) _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q108)
                                                have q206 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q205
                                                have q207 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeaf 0 8192000 q13)
                                                have q208 := HeckeWeil.Money.payLeft 8192000 (q204 + q196) (q14 + q196) q150 q13 q207
                                                have q209 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q208
                                                have q210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q201 _ q206) (HeckeWeil.Money.payLeft _ _ _ q201 _ q209)
                                                have q211 := HeckeWeil.Money.payRight _ _ _ q204 _ (HeckeWeil.Money.payLeaf 24576000 8192000 q15)
                                                let q212 := HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q149
                                                have q213 := HeckeWeil.Money.payLeft 8192000 (q204 + q196) (q204 + q16) q212 q15 q211
                                                have q214 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q213
                                                have q225 := fun (q215 : q161 = q162) (q216 : q158 = q31) (q217 : q158 ≤ q4) (q218 : 0 < q31) => have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q169 _ q174)
                                                  (@HeckeWeil.Money.payLeft 100 q169 _ q177 q4 (@HeckeWeil.Money.payLeft 100 _ q162 _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q217 :); have q224 := (fun (q219 : q5 ≤ 0) =>
                                                  have q221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q167 _ q165 q5 (@HeckeWeil.Money.payRight 1 q161 _ q162 q5 (@HeckeWeil.Money.payLeaf 1 1 q5)))
                                                  (@HeckeWeil.Money.payZero 1 _) q219 :); have q222 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q31 (@HeckeWeil.Money.payZero 100 _)
                                                  (@HeckeWeil.Money.payRight 100 q177 q165 _ q31 q172) q218) q221 :); have q223 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                                                  (@HeckeWeil.Money.payLe 1 _ q166 _ q162 q161 q168 q170 (@HeckeWeil.Money.flipEq q161 q162 q215)) (@HeckeWeil.Money.payLe 100 _ _ _ q31 q158 (HeckeWeil.Money.payRight _ _ _ q169 _ q172)
                                                  (HeckeWeil.Money.payRight _ _ _ q169 _ q174) (@HeckeWeil.Money.flipEq q158 q31 q216))) (HeckeWeil.Money.stepLT _ _ _ q220 q222) :); (HeckeWeil.Money.crash _ q223 :) :);
                                                  (HeckeWeil.Money.refuteLe _ _ q224 :)
                                                have q226 := HeckeWeil.Money.protectCut _ q225 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.rpLog _ _ _ q189 q190) q188 (HeckeWeil.Money.DB.mulPP _ _ q132 q140)
                                                have q227 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q226)
                                                have q228 := HeckeWeil.Money.payLe _ _ _ _ _ _ q210 (HeckeWeil.Money.payLeft _ _ _ q201 _ q214) q227
                                                have q229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 98304000 q26)
                                                have q230 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q229)
                                                let q231 := q204 + q16 + q212
                                                let q232 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231
                                                have q233 := HeckeWeil.Money.payLeaf 0 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                let q234 := HeckeWeil.Money.scale 0 q26
                                                have q235 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payRight _ _ _ q234 _ q233)
                                                have q236 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q235)
                                                let q237 := q234 + HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                have q238 := HeckeWeil.Money.payLeft _ _ _ q237 _ (@HeckeWeil.Money.payRight 98304000 q51 _ q21 q23 (@HeckeWeil.Money.payLeaf 0 98304000 q23))
                                                have q239 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q238)
                                                have q240 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) q226
                                                have q241 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q19) q240
                                                have q242 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 q22) q241
                                                have q243 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q242)
                                                have q244 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q232 _ q230) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q236 q239) q243
                                                have q245 := HeckeWeil.Money.payLeaf 0 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1
                                                have q246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q245
                                                have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q246
                                                let q248 := q24 + q237
                                                let q249 := q248 + q146
                                                have q250 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q247)
                                                let q251 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231 + q249
                                                have q252 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821937716 6931 q251 (q232 + q249) 1 q250
                                                have q253 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219377160000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q253
                                                have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q254
                                                have q256 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q255)
                                                let q257 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1638399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996439229456000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231 + q249
                                                have q258 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821937716 10000 q251 q257 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) q256
                                                have q259 := HeckeWeil.Money.payLt _ _ _ _ _ _ q252 q258 HeckeWeil.Money.LogConst.lower
                                                have q260 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219634030000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q260
                                                have q262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q261
                                                have q263 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q262)
                                                let q264 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231 + q249
                                                have q265 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821963403 10000 q264 q257 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) q263
                                                have q266 := HeckeWeil.Money.payLeaf 0 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1
                                                have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q266
                                                have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q267
                                                have q269 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q268)
                                                let q270 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231 + q249
                                                have q271 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821963403 6932 q264 q270 1 q269
                                                have q272 := HeckeWeil.Money.payLt _ _ _ _ _ _ q265 q271 HeckeWeil.Money.LogConst.upper
                                                have q273 := HeckeWeil.Money.stepLT _ _ _ q244 (HeckeWeil.Money.stepTT _ _ _ q259 q272)
                                                have q274 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q203 q228) q273
                                                have q275 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000 38042000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q276 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q275
                                                have q277 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q276
                                                have q278 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q277)
                                                let q279 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q231
                                                let q280 := q279 + q249
                                                have q281 := HeckeWeil.Money.payScale 2000 19021 q280 q270 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q278
                                                have q282 := HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payRight 8192000 q146 _ q248 _ (@HeckeWeil.Money.payRight 8192000 q114 _ q145 _
                                                  (@HeckeWeil.Money.payRight 8192000 _ _ q113 _ q98)))
                                                have q283 := HeckeWeil.Money.payScale 2000 4096 q280 (q279 + (q248 + (q145 + (q113 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q282
                                                have q284 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                have q285 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q113 _ q73)
                                                have q286 := HeckeWeil.Money.payRight _ _ _ q279 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q285)
                                                have q287 := HeckeWeil.Money.payRight _ _ _ q279 _ (@HeckeWeil.Money.payRight 8192000 _ _ q248 q35 (@HeckeWeil.Money.payRight 8192000 _ q37 q145 q35
                                                  (@HeckeWeil.Money.payLeft 8192000 q113 q36 _ q35 (HeckeWeil.Money.payLeaf 0 8192000 q35))))
                                                have q288 := HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q287 (@HeckeWeil.Money.DB.logPosLe _ q30 (@Real.exp_pos _) q139)
                                                have q289 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q281 q283 q284) q288
                                                have q290 := HeckeWeil.Money.payLeft _ _ _ q16 _ (HeckeWeil.Money.payLeaf 0 8192000 q13)
                                                have q291 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q290)
                                                let q292 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q33 + q37
                                                let q293 := q248 + q292
                                                have q297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q158) _ (HeckeWeil.Money.payLeaf 0 1 q31)
                                                have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q297
                                                have q299 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payLeaf 1 1 q158)
                                                have q300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q299
                                                have q305 := fun (q294 : q158 = q31) (q295 : q158 ≤ q4) => have q301 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q300 (HeckeWeil.Money.flipEq _ _ q294) :); have q304 := (fun
                                                  (q296 : q4 < q31) => have q302 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q158 q4 q300 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q295)
                                                  (@HeckeWeil.Money.payLt 0 _ _ _ q4 q31 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q298 q296) :); (HeckeWeil.Money.crash _
                                                  (HeckeWeil.Money.stepLT _ _ _ q301 q302) :) :); (HeckeWeil.Money.refuteLt _ _ q304 :)
                                                have q306 := HeckeWeil.Money.protectCut _ q305 (HeckeWeil.Money.DB.rpLog _ _ _ q189 q190) q188
                                                have q307 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q31) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q132 q140) q306
                                                have q308 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 8192000 _ _ q279 q32 (@HeckeWeil.Money.payRight 8192000 _ _ q248 q32
                                                  (@HeckeWeil.Money.payLeft 8192000 _ q145 q37 q32 q121))) (HeckeWeil.Money.payLeft _ _ _ q293 _ q291) q307
                                                have q309 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payLeaf 98304000 98304000 q9)
                                                have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q309
                                                have q311 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q17 _ q310)
                                                have q312 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000 98304000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q312
                                                have q314 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q313
                                                let q315 := q17 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q148 + q10))
                                                have q316 := HeckeWeil.Money.payLeft _ _ _ q293 _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q314)
                                                let q317 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q315
                                                have q318 := HeckeWeil.Money.payScale 98304000 1
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q315 + q293) (q317 + q293) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q316
                                                have q319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 98304000 q26)
                                                have q320 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q319)
                                                have q321 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q318 (HeckeWeil.Money.payRight _ _ _ q317 _ q320)
                                                have q322 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 3) q226
                                                have q323 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q6) q322
                                                let q325 := HeckeWeil.Money.scale 4 q22
                                                let q327 := q22 + q25
                                                let q331 := HeckeWeil.Money.scale 2 q25
                                                let q332 := HeckeWeil.Money.scale 0 q22
                                                let q333 := HeckeWeil.Money.scale 1 q327
                                                let q334 := HeckeWeil.Money.scale 1 q8
                                                let q335 := q333 + q334
                                                let q336 := q332 + q331 + q335
                                                let q337 := q325 + q331
                                                have q338 := HeckeWeil.Money.payScale 1 4 q336 (q337 + q335) q22 (@HeckeWeil.Money.payLeft 4 _ _ _ q22 (@HeckeWeil.Money.payLeft 4 _ q325 q331 q22 (@HeckeWeil.Money.payLeaf 0 4 q22)))
                                                let q339 := HeckeWeil.Money.scale 3 q25
                                                have q340 := HeckeWeil.Money.payScale 1 1 q336 (q332 + q339 + q335) q25 (@HeckeWeil.Money.payLeft 1 _ _ q335 q25 (@HeckeWeil.Money.payRight 1 q331 _ q332 q25
                                                  (@HeckeWeil.Money.payLeaf 2 1 q25)))
                                                have q342 := HeckeWeil.Money.payLeft _ _ _ q339 _ (HeckeWeil.Money.payLeaf 0 1 q22)
                                                let q343 := HeckeWeil.Money.scale 0 q327
                                                let q344 := q343 + q334
                                                let q345 := HeckeWeil.Money.scale 1 q22
                                                have q346 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payLeaf 3 1 q25)
                                                have q347 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q344 _ q342) (HeckeWeil.Money.payLeft _ _ _ q344 _ q346)
                                                have q349 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payLeaf 0 1 q8)
                                                let q350 := HeckeWeil.Money.scale 4 q25
                                                let q351 := q345 + q350
                                                let q352 := HeckeWeil.Money.scale 0 q8
                                                have q353 := HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payLeaf 0 1 q327)
                                                let q355 := q333 + q352
                                                have q356 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payLeaf 1 3 q22)
                                                have q357 := HeckeWeil.Money.payLeft 3 q351 (q325 + q350) q355 q22 q356
                                                have q359 := HeckeWeil.Money.payScale 1 2 (q337 + q355) (q325 + q350 + q355) q25 (@HeckeWeil.Money.payLeft 2 q337 _ q355 q25 (@HeckeWeil.Money.payRight 2 q331 q350 q325 q25
                                                  (@HeckeWeil.Money.payLeaf 2 2 q25)))
                                                have q360 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payLeaf 0 1 q8)
                                                have q365 := fun (q324 : HeckeWeil.Money.scale 1 q25 = q325) (q326 : q327 = q327) (q328 : q8 < q327) (q329 : 0 < q22) => have q341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q338 q340
                                                  (@HeckeWeil.Money.flipEq _ q325 q324) :); have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q335 _ q327 (@HeckeWeil.Money.payLeft 1 _ q333 q334 q327
                                                  (@HeckeWeil.Money.payLeaf 0 1 q327))) q347 (HeckeWeil.Money.weakenEq _ _ q326) :); have q354 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q351 _ q349)
                                                  (HeckeWeil.Money.payRight _ _ _ q351 _ q353) q328 :); have q358 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 3 (q351 + q355)) q357 q329 :); have q364 := (fun
                                                  (q330 : q331 ≤ q8) => have q361 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q359 (HeckeWeil.Money.payRight _ _ _ q337 _ q360) q330 :); have q362 := (HeckeWeil.Money.stepTT _ _ _ q354
                                                  (HeckeWeil.Money.stepTL _ _ _ q358 q361) :); have q363 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q341 q348) q362 :); (HeckeWeil.Money.crash _ q363 :) :);
                                                  (HeckeWeil.Money.refuteLe _ _ q364 :)
                                                have q366 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                have q367 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                have q368 := HeckeWeil.Money.NormLemma.tr _ _ _ q367 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                have q369 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q368
                                                have q370 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                have q371 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q369 q370)
                                                have q372 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q371
                                                have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q372)
                                                have q374 := HeckeWeil.Money.NormLemma.tr _ _ _ q373 (HeckeWeil.Money.NormLemma.ti1' q22)
                                                have q375 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 3)))) _ q366 q374
                                                have q376 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q375
                                                have q377 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q375 q376
                                                have q378 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 4))
                                                have q379 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                have q380 := HeckeWeil.Money.NormLemma.tr _ _ _ q379 (HeckeWeil.Money.NormLemma.qp_inv 3 0)
                                                have q381 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q380
                                                have q382 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 3)
                                                have q383 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 4) (HeckeWeil.Money.NormLemma.tr _ _ _ q381 q382)
                                                have q384 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q383
                                                have q385 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q384)
                                                have q386 := HeckeWeil.Money.NormLemma.tr _ _ _ q385 (HeckeWeil.Money.NormLemma.ti1' q8)
                                                have q387 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 4)))) _ q378 q386
                                                have q388 := HeckeWeil.Money.Translate.r_le q3 (mistV u) _ _ q377 q387
                                                have q393 := HeckeWeil.Money.payLeaf 90112000 8192000 (Real.log 1)
                                                have q394 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q393
                                                have q395 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
                                                let q396 := q29 + q292
                                                have q397 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q395)
                                                have q398 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000 16384000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q399 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q398
                                                have q400 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q399
                                                have q401 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q400)
                                                let q402 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q315
                                                have q403 := HeckeWeil.Money.payScale 8192000 2
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q315 + q396) (q402 + q396) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q401
                                                have q404 := HeckeWeil.Money.payRight _ _ _ q29 _ (@HeckeWeil.Money.payLeft 8192000 _ q34 q37 _ (HeckeWeil.Money.payLeft _ _ _ q33 _ q112))
                                                have q405 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q403 (HeckeWeil.Money.payRight _ _ _ q402 _ q404)
                                                have q406 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                have q416 := fun (q407 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q408 : HeckeWeil.Money.scale 10000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q410 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                  (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q407 :); have q411 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                  (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 0 30715692 _))) q408 :); have q415 := (fun (q409 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                  have q413 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q412 q409 :);
                                                  have q414 := (HeckeWeil.Money.stepTT _ _ _ q410 (HeckeWeil.Money.stepTT _ _ _ q411 q413) :); (HeckeWeil.Money.crash _ q414 :) :); (HeckeWeil.Money.refuteLt _ _ q415 :)
                                                have q417 := HeckeWeil.Money.protectCut _ q416 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                have q418 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                  (HeckeWeil.Money.Bridge.dyadic _ _ _ q406 2) HeckeWeil.Money.DB.onePos q417
                                                have q422 := fun (q1 : ¬q3 ≤ mistV u) => have q389 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q388 q1) :); have q390 := (HeckeWeil.Money.protectCut _ q365
                                                  (HeckeWeil.Money.DB.mulScale 3 0 q22) (HeckeWeil.Money.NormLemma.rr q327) q389 q241 :); have q391 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q8) _ q331 _
                                                  (@HeckeWeil.Money.Bridge.dyadic _ q25 q26 (@HeckeWeil.Money.Bridge.right q25) 1) q323 q390 :); have q392 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                  (HeckeWeil.Money.payLeft _ _ _ q293 _ q311) q321 q391 :); have q419 := (HeckeWeil.Money.stepTL _ _ _ q392 (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q405 q418) :);
                                                  have q420 := (HeckeWeil.Money.stepLT _ _ _ q289 (HeckeWeil.Money.stepLT _ _ _ q308 q419) :); have q421 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q77 q194)
                                                  (HeckeWeil.Money.stepTT _ _ _ q274 q420) :); (HeckeWeil.Money.crash _ q421 :)
                                                exact Classical.byContradiction q422)
                                             | (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                let q3 := seedErrV u + 4 * seedErrV u
                                                let q4 := Real.log (Nat.cast (Param.r u.base))
                                                let q5 := HeckeWeil.Money.scale 8192000 (Real.log q4)
                                                let q6 := HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                                let q7 := Real.log q6
                                                let q8 := HeckeWeil.Money.scale 32768000 q7
                                                let q9 := q5 + q8
                                                let q10 := q6 ^ HeckeWeil.Money.NormLemma.qp 0 3
                                                let q11 := q10⁻¹
                                                let q12 := Real.log q11
                                                let q13 := Real.log q10
                                                have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 q12) _ (HeckeWeil.Money.payLeaf 98304000 98304000 q13)
                                                have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q14
                                                have q16 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q9 _ q15)
                                                let q17 := q6 ^ HeckeWeil.Money.NormLemma.qp 0 2
                                                let q18 := Real.log q17
                                                let q19 := HeckeWeil.Money.scale 98304000 q18
                                                let q20 := q17⁻¹
                                                let q21 := Real.log q20
                                                let q22 := q19 + HeckeWeil.Money.scale 98304000 q21
                                                let q23 := HeckeWeil.Money.NormLemma.qp 3 0 * q20
                                                let q24 := Real.log q23
                                                let q25 := HeckeWeil.Money.scale 98304000 q24
                                                let q26 := q25 + HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                let q27 := q22 + q26
                                                let q28 : ℝ := Nat.cast u.base.t
                                                let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q28
                                                let q30 := Real.log q29
                                                let q31 := HeckeWeil.Money.scale 8192000 q30
                                                let q32 := HeckeWeil.Money.scale 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q31
                                                let q33 := Real.log q28
                                                let q34 := HeckeWeil.Money.scale 8192000 q33
                                                let q35 := q34 + (HeckeWeil.Money.scale 8192000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))
                                                let q36 := q32 + q35
                                                let q37 := q27 + q36
                                                have q38 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q16)
                                                have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 196608000 q13) _ (HeckeWeil.Money.payLeaf 98304000 98304000 q12)
                                                have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q39
                                                have q41 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q9 _ q40)
                                                have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ q38 (HeckeWeil.Money.payLeft _ _ _ q37 _ q41) (@HeckeWeil.Money.flipEq q12 _ (@Real.log_inv q10))
                                                have q43 := HeckeWeil.Money.payLeft _ _ _ q36 _ (@HeckeWeil.Money.payLeft 98304000 _ q22 q26 q21 (@HeckeWeil.Money.payRight 98304000 _ _ q19 q21 (@HeckeWeil.Money.payLeaf 0 98304000 q21)))
                                                let q44 := HeckeWeil.Money.scale 196608000 q12
                                                let q45 := HeckeWeil.Money.scale 196608000 q13 + q44
                                                let q46 := q9 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q45)
                                                let q47 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q46
                                                let q48 := HeckeWeil.Money.scale 0 q21
                                                have q49 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payLeaf 0 98304000 q18)
                                                have q50 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q49)
                                                have q51 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q47 _ q50)
                                                have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q47 _ q43) q51 (@HeckeWeil.Money.weakenEq q21 _ (@Real.log_inv q17))
                                                have q53 := HeckeWeil.Money.payLeaf 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 81920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                have q54 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q53
                                                have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q54
                                                let q56 := HeckeWeil.Money.scale 0 q18 + q48
                                                let q57 := q56 + q26
                                                let q58 := q57 + q36
                                                have q59 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q55)
                                                let q60 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q46
                                                let q61 := q60 + q58
                                                have q62 := HeckeWeil.Money.payScale 8192000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q61 (q47 + q58) 1 q59
                                                have q63 := HeckeWeil.Money.payLeaf 8192000 8192000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1) _ q63
                                                have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q64
                                                have q66 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q65)
                                                have q67 := HeckeWeil.Money.payScale 8192000 1 q61
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 16384000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q46 + q58)
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q66
                                                have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q67 (@HeckeWeil.Money.flipEq _ _
                                                  (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                have q69 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q69
                                                have q71 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q70)
                                                have q72 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q71)
                                                have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q72 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                have q74 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q42 q52) (HeckeWeil.Money.stepLL _ _ _ q68 q73)
                                                have q75 := HeckeWeil.Money.payLeaf 8192000 81920000 (Real.log 1)
                                                have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q75
                                                have q77 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q76
                                                let q78 := q32 + (q34 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                have q79 := HeckeWeil.Money.payLeft _ _ _ (q57 + q78) _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q77)
                                                have q80 := HeckeWeil.Money.payLe _ _ _ _ _ _ q79 (@HeckeWeil.Money.payZero 81920000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                                have q81 := HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 90112000 _ q26 q56 _ (@HeckeWeil.Money.payRight 90112000 _ _ q25 _ (@HeckeWeil.Money.payLeaf 8192000 90112000 _)))
                                                let q82 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q46
                                                have q83 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000 180224000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q84 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log 1)) _ q83
                                                have q85 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q84
                                                let q86 := q56 + (q25 + HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) + q78
                                                have q87 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q85)
                                                have q88 := HeckeWeil.Money.payScale 90112000 2 (q82 + q86)
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)) + q46 + q86) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q87
                                                have q89 := HeckeWeil.Money.payLeaf 8192000 90112000 (Real.log 1)
                                                have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q89
                                                have q91 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q90
                                                have q92 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q91)
                                                have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q82 _ q81) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 q92) (@HeckeWeil.Money.weakenEq _ _
                                                  (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                have q94 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q94
                                                have q96 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q95)
                                                let q97 := q25 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                let q98 := q56 + q97
                                                let q99 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q46
                                                have q100 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q96)
                                                let q101 := q98 + (q32 + (q34 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))))
                                                have q102 := HeckeWeil.Money.payScale 8192000 1 (q99 + q101) (q99 + (q98 + q78)) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q100
                                                have q103 := HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 8192000 q97 _ q56 _ (@HeckeWeil.Money.payRight 8192000 _ _ q25 _ (@HeckeWeil.Money.payLeaf 0 8192000 _)))
                                                have q104 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q102 (HeckeWeil.Money.payRight _ _ _ q99 _ q103)
                                                have q105 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                have q106 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q105)
                                                have q107 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q106
                                                have q108 := HeckeWeil.Money.payLe _ _ _ _ _ _ q104 (HeckeWeil.Money.payLeft _ _ _ q101 _ q107) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                have q109 := HeckeWeil.Money.payLeaf 0 8192000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q33 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q109)
                                                let q111 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q9 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q45))
                                                have q112 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q110)
                                                have q113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 8192000 q33)
                                                have q114 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q113)
                                                have q115 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 (HeckeWeil.Money.payRight _ _ _ q111 _ q114)
                                                have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 8192000 8192000 q30)
                                                have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q33 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q116
                                                have q118 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q117)
                                                have q127 := fun (q119 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q120 : HeckeWeil.Money.scale 10000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q122 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                  (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q119 :); have q123 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                  (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 0 48045692 _))) q120 :); have q126 := (fun (q121 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q124 := (HeckeWeil.Money.stepTL _ _ _ q123
                                                  (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q121) :);
                                                  (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q122 q124) :) :); (HeckeWeil.Money.refuteLe _ _ q126 :)
                                                have q128 := HeckeWeil.Money.protectCut _ q127 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                have q129 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                  (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                have q131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q130
                                                have q132 := HeckeWeil.Money.NormLemma.tr _ _ _ q131 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                have q133 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q132
                                                have q134 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q133) (HeckeWeil.Money.NormLemma.rr q28)
                                                have q135 := HeckeWeil.Money.Translate.yes _ _ q134 (Param.t_big u.base)
                                                have q136 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q135
                                                have q137 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q128 q136)
                                                have q138 := HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q118 (HeckeWeil.Money.flipEq _ _ q137)
                                                have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 98304000 _ _ q44 q13
                                                  (HeckeWeil.Money.payLeaf 98304000 98304000 q13))
                                                have q140 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q9 _ q139)
                                                let q141 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 16384000 q30
                                                let q142 := q141 + (HeckeWeil.Money.scale 0 q33 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))))
                                                let q143 := q98 + q142
                                                let q144 := HeckeWeil.Money.scale 98304000 q13
                                                let q145 := q144 + q44
                                                let q146 := HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145
                                                let q147 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q9 + q146) + q143
                                                have q148 := HeckeWeil.Money.payScale 24576000 4 q147 (q111 + q143) q13 (HeckeWeil.Money.payLeft _ _ _ q143 _ q140)
                                                have q149 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 24576000 q9 _ q146 q7 (@HeckeWeil.Money.payRight 24576000 q8 _ q5 q7
                                                  (@HeckeWeil.Money.payLeaf 32768000 24576000 q7)))
                                                let q150 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q5 + HeckeWeil.Money.scale 57344000 q7 + q146) + q143
                                                have q151 := HeckeWeil.Money.payScale 24576000 1 q147 q150 q7 (HeckeWeil.Money.payLeft _ _ _ q143 _ q149)
                                                let q154 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q28)
                                                let q157 := HeckeWeil.Money.scale 1 q6
                                                let q158 := HeckeWeil.Money.scale 100 q4
                                                let q160 := HeckeWeil.Money.scale 100 q29 + HeckeWeil.Money.scale 100 q154
                                                let q161 := HeckeWeil.Money.scale 0 q4 + q157 + q160
                                                have q162 := HeckeWeil.Money.payScale 1 100 q161 (q158 + q157 + q160) q4 (@HeckeWeil.Money.payLeft 100 _ _ _ q4 (@HeckeWeil.Money.payLeft 100 _ q158 q157 q4
                                                  (@HeckeWeil.Money.payLeaf 0 100 q4)))
                                                have q163 := HeckeWeil.Money.payScale 1 1 q161 (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q6 + q160) q6 (@HeckeWeil.Money.payLeft 1 _ _ q160 q6
                                                  (@HeckeWeil.Money.payRight 1 q157 _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)))
                                                have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q154) _ (HeckeWeil.Money.payLeaf 0 100 q29)
                                                have q166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q6) _ q165
                                                have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 100 100 q154)
                                                have q168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q4 + HeckeWeil.Money.scale 2 q6) _ q167
                                                have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29 + HeckeWeil.Money.scale 100 q154) _ (@HeckeWeil.Money.payRight 1 q157 _ q158 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))
                                                have q172 := HeckeWeil.Money.payZero 1 (q158 + q157 + (HeckeWeil.Money.scale 0 q29 + HeckeWeil.Money.scale 100 q154))
                                                have q176 := fun (q152 : 0 < q29) (q153 : q154 ≤ q4) (q155 : q154 = q29) (q156 : q157 = q158) => have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q162 q163 (HeckeWeil.Money.flipEq _ _ q156) :);
                                                  have q169 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q168 (HeckeWeil.Money.flipEq _ _ q155) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q168 (@HeckeWeil.Money.payLeft 100 _ _ _ q4
                                                  (@HeckeWeil.Money.payLeft 100 _ q158 _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q153 :); have q175 := (fun (q159 : q6 < 0) => have q173 := (HeckeWeil.Money.stepTT _ _ _
                                                  (HeckeWeil.Money.payLt _ _ _ _ _ _ q171 q172 q159) (@HeckeWeil.Money.payLt 99 _ _ _ _ q29 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q160 _ q29 q165) q152) :);
                                                  have q174 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q164 q169) (HeckeWeil.Money.stepLT _ _ _ q170 q173) :); (HeckeWeil.Money.crash _ q174 :) :);
                                                  (HeckeWeil.Money.refuteLt _ _ q175 :)
                                                have q177 := HeckeWeil.Money.DB.rpPos _ q28 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                have q178 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                  (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q28 q28 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q28)))
                                                have q180 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q178 q179) (Param.r_eq u.base)
                                                have q181 := HeckeWeil.Money.DB.logPosLe _ _ q177 (HeckeWeil.Money.flipEq _ _ q180)
                                                have q182 := HeckeWeil.Money.NormLemma.ticomm q28 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q183 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                have q184 := HeckeWeil.Money.protectCut _ q176 (HeckeWeil.Money.DB.mulPP _ _ q128 q136) q181 (HeckeWeil.Money.DB.rpLog _ _ _ q182 q183) (HeckeWeil.Money.DB.mulScale 99 0 q4)
                                                have q185 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 3 q184)
                                                have q186 := HeckeWeil.Money.stepLL _ _ _ q138 (HeckeWeil.Money.payLe _ _ _ _ _ _ q148 q151 q185)
                                                have q187 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q80 q93) (HeckeWeil.Money.stepLL _ _ _ q108 q186)
                                                have q188 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 32768000 _ _ q146 q7 (@HeckeWeil.Money.payRight 32768000 _ _ q5 q7
                                                  (@HeckeWeil.Money.payLeaf 24576000 32768000 q7)))
                                                let q189 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + (q5 + HeckeWeil.Money.scale 24576000 q7 + q146)
                                                let q190 := q189 + q143
                                                have q191 := HeckeWeil.Money.payScale 32768000 1 q190 q150 q7 (HeckeWeil.Money.payLeft _ _ _ q143 _ q188)
                                                let q192 := q19 + q48 + q97 + q142
                                                have q193 := HeckeWeil.Money.payScale 32768000 3 q190 (q189 + q192) q18 (@HeckeWeil.Money.payRight 98304000 q143 _ q189 q18 (@HeckeWeil.Money.payLeft 98304000 q98 _ q142 q18
                                                  (@HeckeWeil.Money.payLeft 98304000 q56 _ q97 q18 q49)))
                                                have q194 := HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q193 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q6 0 2 q184))
                                                have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q4) + HeckeWeil.Money.scale 24576000 q7) _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q105)
                                                have q196 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q195
                                                have q197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24576000 q7) _ (HeckeWeil.Money.payLeaf 0 8192000 (Real.log q4))
                                                have q198 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q197)
                                                have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q196) (HeckeWeil.Money.payLeft _ _ _ q192 _ q198)
                                                have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q4)) _ (HeckeWeil.Money.payLeaf 24576000 8192000 q7)
                                                have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145) _ q200
                                                have q202 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q201
                                                have q213 := fun (q203 : q157 = q158) (q204 : q154 = q29) (q205 : q154 ≤ q4) (q206 : 0 < q29) => have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q168 (@HeckeWeil.Money.payLeft 100 _ _ _ q4
                                                  (@HeckeWeil.Money.payLeft 100 _ q158 _ q4 (@HeckeWeil.Money.payLeaf 0 100 q4))) q205 :); have q212 := (fun (q207 : q6 ≤ 0) => have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                  (@HeckeWeil.Money.payLeft 1 _ _ q160 q6 (@HeckeWeil.Money.payRight 1 q157 _ q158 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))) (@HeckeWeil.Money.payZero 1 _) q207 :);
                                                  have q210 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q29 (@HeckeWeil.Money.payZero 100 _) (@HeckeWeil.Money.payRight 100 _ q160 _ q29 q165) q206) q209 :);
                                                  have q211 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ q161 _ q158 q157 q162 q163 (@HeckeWeil.Money.flipEq q157 q158 q203))
                                                  (@HeckeWeil.Money.payLe 100 _ _ _ q29 q154 q166 q168 (@HeckeWeil.Money.flipEq q154 q29 q204))) (HeckeWeil.Money.stepLT _ _ _ q208 q210) :); (HeckeWeil.Money.crash _ q211 :) :);
                                                  (HeckeWeil.Money.refuteLe _ _ q212 :)
                                                have q214 := HeckeWeil.Money.protectCut _ q213 (HeckeWeil.Money.DB.mulScale 99 0 q4) (HeckeWeil.Money.DB.rpLog _ _ _ q182 q183) q181 (HeckeWeil.Money.DB.mulPP _ _ q128 q136)
                                                have q215 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q214)
                                                have q216 := HeckeWeil.Money.payLe _ _ _ _ _ _ q199 (HeckeWeil.Money.payLeft _ _ _ q192 _ q202) q215
                                                have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 0 98304000 q24)
                                                have q218 := HeckeWeil.Money.payRight _ _ _ (q19 + q48) _ q217
                                                let q219 := HeckeWeil.Money.scale 0 (Real.log q4) + q8 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145)
                                                let q220 := HeckeWeil.Money.scale 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219
                                                have q221 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q218)
                                                have q222 := HeckeWeil.Money.payLeaf 0 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q24) _ q222
                                                have q224 := HeckeWeil.Money.payRight _ _ _ (q19 + q48) _ q223
                                                have q225 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q224)
                                                have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                                                  (@HeckeWeil.Money.payRight 98304000 q48 _ q19 q21 (@HeckeWeil.Money.payLeaf 0 98304000 q21))
                                                have q227 := HeckeWeil.Money.payRight _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q142 _ q226)
                                                have q228 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 2) q214
                                                have q229 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q17) q228
                                                have q230 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 q20) q229
                                                have q231 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q230)
                                                have q232 := HeckeWeil.Money.payLe _ _ _ _ _ _ q221 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q225 q227) q231
                                                have q233 := HeckeWeil.Money.payLeaf 0 567787519999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1
                                                have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q233
                                                have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q234
                                                let q236 := q22 + (HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 98304000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                let q237 := q236 + q142
                                                have q238 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q235)
                                                let q239 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219 + q237
                                                have q240 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821937716 6931 q239 (q220 + q237) 1 q238
                                                have q241 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219852296000 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219377160000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q241
                                                have q243 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q242
                                                have q244 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q243)
                                                let q245 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1638399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996439229456000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219 + q237
                                                have q246 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821937716 10000 q239 q245 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) q244
                                                have q247 := HeckeWeil.Money.payLt _ _ _ _ _ _ q240 q246 HeckeWeil.Money.LogConst.lower
                                                have q248 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219634030000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q248
                                                have q250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q249
                                                have q251 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q250)
                                                let q252 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219 + q237
                                                have q253 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821963403 10000 q252 q245 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) q251
                                                have q254 := HeckeWeil.Money.payLeaf 0 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1
                                                have q255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q254
                                                have q256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q255
                                                have q257 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q256)
                                                let q258 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219595426000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219 + q237
                                                have q259 := HeckeWeil.Money.payScale 81919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999821963403 6932 q252 q258 1 q257
                                                have q260 := HeckeWeil.Money.payLt _ _ _ _ _ _ q253 q259 HeckeWeil.Money.LogConst.upper
                                                have q261 := HeckeWeil.Money.stepLT _ _ _ q232 (HeckeWeil.Money.stepTT _ _ _ q247 q260)
                                                have q262 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q194 q216) q261
                                                have q263 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000 38042000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q263
                                                have q265 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q264
                                                have q266 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q219 _ q265)
                                                let q267 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q219
                                                let q268 := q267 + q237
                                                have q269 := HeckeWeil.Money.payScale 2000 19021 q268 q258 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q266
                                                have q270 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payRight 8192000 q142 _ q236 _ (@HeckeWeil.Money.payRight 8192000 _ _ q141 _
                                                  (@HeckeWeil.Money.payRight 8192000 _ _ _ _ q95)))
                                                have q271 := HeckeWeil.Money.payScale 2000 4096 q268 (q267 + (q236 + (q141 + (HeckeWeil.Money.scale 0 q33 + (HeckeWeil.Money.scale 16384000 (Real.log (Real.exp
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 8192000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q270
                                                have q272 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q33) _ q70
                                                have q274 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q273)
                                                have q275 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payRight 8192000 _ _ q236 q33 (@HeckeWeil.Money.payRight 8192000 _ q35 q141 q33
                                                  (@HeckeWeil.Money.payLeft 8192000 _ q34 _ q33 (HeckeWeil.Money.payLeaf 0 8192000 q33))))
                                                have q276 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q267 _ q274) q275 (@HeckeWeil.Money.DB.logPosLe _ q28 (@Real.exp_pos _) q135)
                                                have q277 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q271 q272) q276
                                                let q278 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q31 + q35
                                                let q279 := q236 + q278
                                                have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q145) _ (@HeckeWeil.Money.payLeft 8192000 _ q5 q8 _
                                                  (HeckeWeil.Money.payLeaf 0 8192000 (Real.log q4)))
                                                have q281 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ q280
                                                have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q154) _ (HeckeWeil.Money.payLeaf 0 1 q29)
                                                have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q285
                                                have q287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 1 1 q154)
                                                have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q4) _ q287
                                                have q293 := fun (q282 : q154 = q29) (q283 : q154 ≤ q4) => have q289 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q288 (HeckeWeil.Money.flipEq _ _ q282) :); have q292 := (fun
                                                  (q284 : q4 < q29) => have q290 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q154 q4 q288 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q283)
                                                  (@HeckeWeil.Money.payLt 0 _ _ _ q4 q29 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payLeaf 1 1 q4)) q286 q284) :); (HeckeWeil.Money.crash _
                                                  (HeckeWeil.Money.stepLT _ _ _ q289 q290) :) :); (HeckeWeil.Money.refuteLt _ _ q292 :)
                                                have q294 := HeckeWeil.Money.protectCut _ q293 (HeckeWeil.Money.DB.rpLog _ _ _ q182 q183) q181
                                                have q295 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q29) _ _ _ (HeckeWeil.Money.Bridge.right q4) (HeckeWeil.Money.DB.mulPP _ _ q128 q136) q294
                                                have q296 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 8192000 _ _ q267 q30 (@HeckeWeil.Money.payRight 8192000 _ _ q236 q30
                                                  (@HeckeWeil.Money.payLeft 8192000 _ q141 q35 q30 q116))) (HeckeWeil.Money.payLeft _ _ _ q279 _ q281) q295
                                                have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 98304000 _ q44 q144 q12
                                                  (HeckeWeil.Money.payLeaf 98304000 98304000 q12))
                                                have q298 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q9 _ q297)
                                                let q299 := q9 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q144 + HeckeWeil.Money.scale 98304000 q12))
                                                have q300 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000 98304000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 98304000 (Real.log 1)) _ q300
                                                have q302 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q301
                                                have q303 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q302)
                                                let q304 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q299
                                                have q305 := HeckeWeil.Money.payScale 98304000 1
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219557384000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 98304000 (Real.log 1)) + q299 + q279) (q304 + q279) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q303
                                                have q306 := HeckeWeil.Money.payLeft _ _ _ q278 _ (@HeckeWeil.Money.payRight 98304000 _ q26 q22 q24 (@HeckeWeil.Money.payLeft 98304000 _ q25 _ q24 (HeckeWeil.Money.payLeaf 0 98304000 q24)))
                                                have q307 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q305 (HeckeWeil.Money.payRight _ _ _ q304 _ q306)
                                                have q308 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 3) q214
                                                have q309 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q10) q308
                                                let q311 := HeckeWeil.Money.scale 4 q20
                                                let q313 := q20 + q23
                                                let q317 := HeckeWeil.Money.scale 2 q23
                                                let q318 := HeckeWeil.Money.scale 0 q20
                                                let q319 := HeckeWeil.Money.scale 1 q313
                                                let q320 := q319 + HeckeWeil.Money.scale 1 q11
                                                let q321 := q318 + q317 + q320
                                                let q322 := q311 + q317
                                                have q323 := HeckeWeil.Money.payScale 1 4 q321 (q322 + q320) q20 (@HeckeWeil.Money.payLeft 4 _ _ _ q20 (@HeckeWeil.Money.payLeft 4 _ q311 q317 q20 (@HeckeWeil.Money.payLeaf 0 4 q20)))
                                                have q324 := HeckeWeil.Money.payScale 1 1 q321 (q318 + HeckeWeil.Money.scale 3 q23 + q320) q23 (@HeckeWeil.Money.payLeft 1 _ _ q320 q23 (@HeckeWeil.Money.payRight 1 q317 _ q318 q23
                                                  (@HeckeWeil.Money.payLeaf 2 1 q23)))
                                                have q326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q23) _ (HeckeWeil.Money.payLeaf 0 1 q20)
                                                have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q313 + HeckeWeil.Money.scale 1 q11) _ q326
                                                have q328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q20) _ (HeckeWeil.Money.payLeaf 3 1 q23)
                                                have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q313 + HeckeWeil.Money.scale 1 q11) _ q328
                                                have q331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q313) _ (HeckeWeil.Money.payLeaf 0 1 q11)
                                                have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q20 + HeckeWeil.Money.scale 4 q23) _ q331
                                                have q333 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q11) _ (HeckeWeil.Money.payLeaf 0 1 q313)
                                                have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q20 + HeckeWeil.Money.scale 4 q23) _ q333
                                                let q335 := q319 + HeckeWeil.Money.scale 0 q11
                                                have q336 := HeckeWeil.Money.payZero 3 (HeckeWeil.Money.scale 1 q20 + HeckeWeil.Money.scale 4 q23 + q335)
                                                have q337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q23) _ (HeckeWeil.Money.payLeaf 1 3 q20)
                                                have q339 := HeckeWeil.Money.payScale 1 2 (q322 + q335) (q311 + HeckeWeil.Money.scale 4 q23 + q335) q23 (@HeckeWeil.Money.payLeft 2 q322 _ q335 q23 (@HeckeWeil.Money.payRight 2 q317 _ q311 q23
                                                  (@HeckeWeil.Money.payLeaf 2 2 q23)))
                                                have q340 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payRight 1 _ _ q319 q11 (HeckeWeil.Money.payLeaf 0 1 q11))
                                                have q345 := fun (q310 : HeckeWeil.Money.scale 1 q23 = q311) (q312 : q313 = q313) (q314 : q11 < q313) (q315 : 0 < q20) => have q325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q324
                                                  (@HeckeWeil.Money.flipEq _ q311 q310) :); have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q320 _ q313 (@HeckeWeil.Money.payLeft 1 _ q319 _ q313
                                                  (@HeckeWeil.Money.payLeaf 0 1 q313))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 q329) (HeckeWeil.Money.weakenEq _ _ q312) :); have q338 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q336
                                                  (HeckeWeil.Money.payLeft _ _ _ q335 _ q337) q315 :); have q344 := (fun (q316 : q317 ≤ q11) => have q341 := (HeckeWeil.Money.stepTL _ _ _ q338
                                                  (HeckeWeil.Money.payLe _ _ _ _ _ _ q339 q340 q316) :); have q342 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q332 q334 q314) q341 :);
                                                  have q343 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q325 q330) q342 :); (HeckeWeil.Money.crash _ q343 :) :); (HeckeWeil.Money.refuteLe _ _ q344 :)
                                                have q346 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 3))
                                                have q347 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 2)
                                                have q348 := HeckeWeil.Money.NormLemma.tr _ _ _ q347 (HeckeWeil.Money.NormLemma.qp_inv 2 0)
                                                have q349 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q348
                                                have q350 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 2)
                                                have q351 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q349 q350)
                                                have q352 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q351
                                                have q353 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q352)
                                                have q354 := HeckeWeil.Money.NormLemma.tr _ _ _ q353 (HeckeWeil.Money.NormLemma.ti1' q20)
                                                have q355 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 3)))) _ q346 q354
                                                have q356 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q355
                                                have q357 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q355 q356
                                                have q358 := HeckeWeil.Money.Translate.rdiv 1 (@HPow.hPow ℝ ℝ ℝ _ (L u) (1 / 4))
                                                have q359 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                have q360 := HeckeWeil.Money.NormLemma.tr _ _ _ q359 (HeckeWeil.Money.NormLemma.qp_inv 3 0)
                                                have q361 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q360
                                                have q362 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 3)
                                                have q363 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 4) (HeckeWeil.Money.NormLemma.tr _ _ _ q361 q362)
                                                have q364 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (@HeckeWeil.Money.NormLemma.rr q4)
                                                  (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q4 _)) q363
                                                have q365 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q364)
                                                have q366 := HeckeWeil.Money.NormLemma.tr _ _ _ q365 (HeckeWeil.Money.NormLemma.ti1' q11)
                                                have q367 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ 1 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q4 * 100) (1 / 4)))) _ q358 q366
                                                have q368 := HeckeWeil.Money.Translate.r_le q3 (mistV u) _ _ q357 q367
                                                have q373 := HeckeWeil.Money.payLeaf 90112000 8192000 (Real.log 1)
                                                have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))) _ q373
                                                have q375 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q374
                                                let q376 := q27 + q278
                                                have q377 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q375)
                                                have q378 := HeckeWeil.Money.payLeaf 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000 16384000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 90112000 (Real.log 1)) _ q378
                                                have q380 := HeckeWeil.Money.payRight _ _ _
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q379
                                                have q381 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q380)
                                                let q382 := HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219672072000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q299
                                                have q383 := HeckeWeil.Money.payScale 8192000 2
                                                  (HeckeWeil.Money.scale 567869439999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998765850309596 1 + HeckeWeil.Money.scale 8192000
                                                  (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998219655688000
                                                  (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 90112000 (Real.log 1)) + q299 + q376) (q382 + q376) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q381
                                                have q384 := HeckeWeil.Money.payRight _ _ _ q27 _ (@HeckeWeil.Money.payLeft 8192000 _ q32 q35 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q109))
                                                have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q383 (HeckeWeil.Money.payRight _ _ _ q382 _ q384)
                                                have q386 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                have q392 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                have q396 := fun (q387 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q388 : HeckeWeil.Money.scale 10000 (Real.log
                                                  (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q390 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                  (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q387 :); have q391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                  (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                  (@HeckeWeil.Money.payLeaf 0 30715692 _))) q388 :); have q395 := (fun (q389 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                  have q393 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q392 q389 :);
                                                  have q394 := (HeckeWeil.Money.stepTT _ _ _ q390 (HeckeWeil.Money.stepTT _ _ _ q391 q393) :); (HeckeWeil.Money.crash _ q394 :) :); (HeckeWeil.Money.refuteLt _ _ q395 :)
                                                have q397 := HeckeWeil.Money.protectCut _ q396 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                have q398 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                  (HeckeWeil.Money.Bridge.dyadic _ _ _ q386 2) HeckeWeil.Money.DB.onePos q397
                                                have q402 := fun (q1 : ¬q3 ≤ mistV u) => have q369 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q368 q1) :); have q370 := (HeckeWeil.Money.protectCut _ q345
                                                  (HeckeWeil.Money.DB.mulScale 3 0 q20) (HeckeWeil.Money.NormLemma.rr q313) q369 q229 :); have q371 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q11) _ q317 _
                                                  (@HeckeWeil.Money.Bridge.dyadic _ q23 q24 (@HeckeWeil.Money.Bridge.right q23) 1) q309 q370 :); have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                  (HeckeWeil.Money.payLeft _ _ _ q279 _ q298) q307 q371 :); have q399 := (HeckeWeil.Money.stepTL _ _ _ q372 (HeckeWeil.Money.payLe _ _ _ _ _ _ q377 q385 q398) :);
                                                  have q400 := (HeckeWeil.Money.stepLT _ _ _ q277 (HeckeWeil.Money.stepLT _ _ _ q296 q399) :); have q401 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q74 q187)
                                                  (HeckeWeil.Money.stepTT _ _ _ q262 q400) :); (HeckeWeil.Money.crash _ q401 :)
                                                exact Classical.byContradiction q402))))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
