-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Packet
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead

/-!
# Cell readings for the edge star
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : Param) := Fin u.d → ℤ
abbrev Key (u : Param) := Fin u.d → u.Γ

variable {u : Param} {X : Type*} [Flags X]
  (m : Meter X) (p : Packet u) (q : Key u) (e : Dir u)

/-- Tag paired with the digit. -/
def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)

/-- Code compressing directions to the small alphabet at each cell. -/
def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [Packet.tag, tag, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [Packet.tag, tag, p.m.dep h]

def root := m.f u (joint p q 0)

def point := m.f u (p.tag q e)

def bit := m.f u p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

/-- The root can equivalently be formed from any direction.
No translation or wrap error needed -- the pair of readings gives exactly the
same partition of tape outcomes. -/
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

set_option maxHeartbeats 4000000 in
lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := Real.log (Nat.cast (Param.r u))
                                 let qq4 := qq2⁻¹
                                 have qq8 := fun (qq3 : qq4 < 0) => have qq7 := (fun (qq5 : 0 ≤ qq2) => have qq6 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq2) qq5 :); (HeckeWeil.Money.absurdLe _ _ qq6 qq3 :) :);
                                   (HeckeWeil.Money.refuteLe _ _ qq7 :)
                                 let qq11 := qq4 * Param.g u
                                 have qq18 := fun (qq13 : qq11 < 0) (qq14 : 0 ≤ qq4) => have qq17 := (fun (qq15 : 0 ≤ Param.g u) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq14 qq15) qq13 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq17 :)
                                 have qq23 := fun (qq19 : 0 ≤ qq4) => have qq22 := (fun (qq20 : qq2 < 0) => have qq21 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq2) qq20 :); (HeckeWeil.Money.absurdLt _ _ qq21 qq19 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ qq22 :)
                                 have qq27 := fun (qq9 : HeckeWeil.Money.NormLemma.qp 39999999999 0 * qq2 ≤ Param.g u) (qq10 : qq11 < 0) => have qq26 := (fun (qq12 : 0 ≤ qq4) => have qq24 := (HeckeWeil.Money.DB.Same.nn
                                   (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq2) (HeckeWeil.Money.protectCut _ qq23 qq12) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq18 qq10 qq12)
                                   (HeckeWeil.Money.stepLL _ _ _ qq24 qq9) :) :); (HeckeWeil.Money.refuteLe _ _ qq26 :)
                                 have qq28 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                 have qq29 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
                                 have qq30 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq28 qq29) (HeckeWeil.Money.NormLemma.rr qq2)
                                 have qq31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                                 have qq32 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast Param.B * Param.h u) _ _ (HeckeWeil.Money.NormLemma.rr (Param.g u)) qq30
                                 have qq33 := HeckeWeil.Money.Translate.yes _ _ qq32 (Param.g_eq u)
                                 have qq34 := HeckeWeil.Money.Translate.rdiv (Param.g u) (Param.h u)
                                 have qq35 := HeckeWeil.Money.NormLemma.tr _ (Param.g u * qq4) _ qq34 (HeckeWeil.Money.NormLemma.ticomm (Param.g u) qq4)
                                 have qq36 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq35
                                 have qq45 := fun (qq40 : qq11 ≤ 0) (qq41 : qq4 < 0) => have qq44 := (fun (qq42 : Param.g u < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMM _ _ qq41 qq42) qq40 :);
                                   (HeckeWeil.Money.refuteLt _ _ qq44 :)
                                 have qq48 := fun (qq1 : ¬0 ≤ Param.g u / Param.h u) => have qq37 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq36 qq1) :); have qq38 := (HeckeWeil.Money.protectCut _ qq27
                                   (HeckeWeil.Money.flipEq _ _ qq33) qq37 :); have qq39 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq2) (HeckeWeil.Money.protectCut _ qq8 qq38) :);
                                   have qq46 := (HeckeWeil.Money.protectCut _ qq45 (HeckeWeil.Money.relax _ _ qq37) qq38 :); have qq47 := (HeckeWeil.Money.stepLL _ _ _ qq46 (@HeckeWeil.Money.weakenEq _ _ qq33) :);
                                   (HeckeWeil.Money.badPair _ _ qq39 qq47 :)
                                 exact Classical.byContradiction qq48))]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast u.t
     let qq3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq2
     let qq4 : ℝ := Nat.cast (Param.r u)
     let qq5 := Real.log qq4
     have qq14 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq7 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq6 :);
       have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq7 :); have qq13 := (fun (qq8 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq11 := (HeckeWeil.Money.stepTL _ _ _ qq10
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq8) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ qq9 qq11) :) :); (HeckeWeil.Money.refuteLe _ _ qq13 :)
     have qq15 := HeckeWeil.Money.protectCut _ qq14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq17
     have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ qq18 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq19
     have qq21 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq20) (HeckeWeil.Money.NormLemma.rr qq2)
     have qq22 := HeckeWeil.Money.Translate.yes _ _ qq21 (Param.t_big u)
     have qq23 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq22
     let qq25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq2)
     have qq28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq25) _ (HeckeWeil.Money.payLeaf 0 1 qq3)
     have qq29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq28
     have qq30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq3) _ (HeckeWeil.Money.payLeaf 1 1 qq25)
     have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq30
     have qq36 := fun (qq24 : qq25 = qq3) (qq26 : qq25 ≤ qq5) => have qq32 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq29 qq31 (HeckeWeil.Money.flipEq _ _ qq24) :); have qq35 := (fun (qq27 : qq5 < qq3) =>
       have qq33 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq25 qq5 qq31 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq26) (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq3
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq29 qq27) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq32 qq33) :) :); (HeckeWeil.Money.refuteLt _ _ qq35 :)
     have qq37 := HeckeWeil.Money.NormLemma.ticomm qq2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq38 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq39 := HeckeWeil.Money.DB.rpPos _ qq2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq40 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq2)
     have qq41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq40
     have qq42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq41
     have qq43 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq42
     have qq44 := HeckeWeil.Money.Translate.yes _ _ qq43 (Param.r_eq u)
     have qq45 := HeckeWeil.Money.DB.logPosLe _ _ qq39 (HeckeWeil.Money.flipEq _ _ qq44)
     have qq46 := HeckeWeil.Money.protectCut _ qq36 (HeckeWeil.Money.DB.rpLog _ _ _ qq37 qq38) qq45
     have qq47 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq3) _ _ _ (HeckeWeil.Money.Bridge.right qq5) (HeckeWeil.Money.DB.mulPP _ _ qq15 qq23) qq46
     let qq49 := qq5⁻¹
     have qq53 := fun (qq48 : qq49 ≤ 0) => have qq52 := (fun (qq50 : 0 < qq5) => have qq51 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq5) qq50 :); (HeckeWeil.Money.absurdLt _ _ qq51 qq48 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq52 :)
     have qq59 := fun (qq54 : 0 < qq49 * Param.g u) (qq55 : Param.g u ≤ 0) => have qq58 := (fun (qq56 : 0 ≤ qq49) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq56 qq55) qq54 :); (HeckeWeil.Money.refuteLe _ _ qq58 :)
     have qq60 := HeckeWeil.Money.Translate.rdiv (Param.g u) (Param.h u)
     have qq61 := HeckeWeil.Money.NormLemma.ticomm (Param.g u) qq49
     have qq62 := HeckeWeil.Money.NormLemma.tr _ (Param.g u * qq49) _ qq60 qq61
     have qq63 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq64 := HeckeWeil.Money.NormLemma.tr _ _ _ qq63 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
     have qq65 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq64
     have qq66 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ qq62 qq65
     let qq70 := HeckeWeil.Money.NormLemma.qp 39999999999 0 * qq5
     let qq71 := HeckeWeil.Money.scale 1 qq70
     let qq72 := HeckeWeil.Money.scale 40000000000 qq5
     let qq74 := Real.log (qq4 ^ 100)
     let qq75 := Real.log qq49
     let qq76 := Real.log qq5
     let qq77 := Real.log (qq49 * Param.g u)
     let qq78 := Real.log (Param.g u)
     let qq79 := qq75 + qq78
     let qq80 := Real.log qq70
     let qq88 := Real.log qq2
     have qq102 := HeckeWeil.Money.payLeaf 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq102
     let qq104 := HeckeWeil.Money.scale 10000 qq76
     let qq105 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
     let qq106 := Real.log qq3
     let qq107 := HeckeWeil.Money.scale 10000 qq106
     let qq108 := HeckeWeil.Money.scale 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq107
     let qq109 := HeckeWeil.Money.scale 10000 qq88 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let qq110 := qq108 + qq109
     have qq111 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (HeckeWeil.Money.payLeft _ _ _ qq105 _ qq103)
     let qq112 := HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq105
     let qq113 := qq112 + qq110
     let qq114 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq105
     have qq115 := HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq113 (qq114 + qq110) 1 qq111
     have qq116 := HeckeWeil.Money.payLeaf 10000 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1) _ qq116
     have qq118 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (HeckeWeil.Money.payLeft _ _ _ qq105 _ qq117)
     have qq119 := HeckeWeil.Money.payScale 10000 1 qq113 (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 20000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq105 + qq110)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq118
     have qq121 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 qq88) _ qq121
     have qq123 := HeckeWeil.Money.payRight _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq122)
     have qq125 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq126 := HeckeWeil.Money.scale 0 qq88 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq127 := HeckeWeil.Money.payLeft _ _ _ qq126 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq125)
     have qq128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 0 10000 qq88)
     have qq129 := HeckeWeil.Money.payRight _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq128)
     have qq130 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq112 _ qq127) qq129
     let qq131 := HeckeWeil.Money.scale 20000 qq106
     have qq132 := HeckeWeil.Money.payRight 10000 qq107 qq131 (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq106 (HeckeWeil.Money.payLeaf 10000 10000 qq106)
     have qq133 := HeckeWeil.Money.payRight _ _ _ qq112 _ (HeckeWeil.Money.payLeft _ _ _ qq126 _ qq132)
     have qq136 := HeckeWeil.Money.payLeaf 0 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1
     have qq137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq136
     let qq138 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq131 + qq126
     have qq139 := HeckeWeil.Money.payLeft _ _ _ qq138 _ (HeckeWeil.Money.payLeft _ _ _ qq105 _ qq137)
     let qq140 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq105 + qq138
     have qq141 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 6931 qq140 (qq112 + qq138) 1 qq139
     have qq142 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq142)
     let qq144 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq104) + qq138
     have qq145 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006932 10000 qq140 qq144 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq138 _ qq143)
     have qq148 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069330000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069310000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq148)
     let qq150 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
     let qq151 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq150 + qq138
     have qq152 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006931 10000 qq151 qq144 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq138 _ qq149)
     have qq153 := HeckeWeil.Money.payLeaf 0 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1
     have qq154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq153
     have qq155 := HeckeWeil.Money.payLeft _ _ _ qq138 _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq154)
     let qq156 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq150
     have qq157 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006931 6932 qq151 (qq156 + qq138) 1 qq155
     have qq160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeaf 10000 10000 qq76)
     have qq161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq160
     let qq162 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq107 + qq109
     have qq164 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048045692 1 + HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq104 _ qq164)
     have qq166 := HeckeWeil.Money.payScale 10000 1 (qq114 + qq162) (qq156 + qq162) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq165)
     have qq167 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq166 (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq161)
     have qq168 := HeckeWeil.Money.payRight _ _ _ qq114 _ (@HeckeWeil.Money.payLeft 10000 _ qq108 qq109 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq125))
     have qq169 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq5) 1
     have qq170 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq175 := fun (qq171 : 0 < qq70) => have qq174 := (fun (qq172 : qq5 ≤ 0) => have qq173 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq5) qq172 :); (HeckeWeil.Money.absurdLe _ _ qq173 qq171 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq174 :)
     have qq184 := fun (qq69 : qq71 = qq72 → Param.g u = qq70 → qq25 = qq3 → 0 < Param.g u → qq5 ≤ qq25 → 0 < qq3) (qq73 : qq74 = HeckeWeil.Money.scale 100 qq5 → qq75 = -qq76 → Real.log 1 = 0 → Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → qq77 = qq79 → qq80 = Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0) + qq76 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → qq74 < qq77 → qq78 ≤ qq80 → HeckeWeil.Money.scale 1739 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 2 qq5 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq81 : qq3 ≤ qq5) (qq82 : qq74 < qq77) (qq83 : qq5 ≤ qq25) (qq84 : qq25 = qq3) (qq85 : qq77 = qq79)
       (qq86 : Param.g u ≤ qq70) (qq87 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq88) (qq89 : HeckeWeil.Money.scale 1739
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq90 : Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq91 : Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)) (qq92 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq93 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq94 : Real.log 1 = 0) (qq95 : Param.g u = qq70) (qq96 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq97 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq98 : qq71 = qq72) (qq99 : qq75 = -qq76) (qq100 : qq74 = HeckeWeil.Money.scale 100 qq5) => have qq120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq115 qq119 (@HeckeWeil.Money.flipEq _ _ qq97) :);
       have qq124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq118 qq123 (@HeckeWeil.Money.flipEq _ _ qq96) :); have qq146 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq141 qq145 qq93 :);
       have qq158 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq152 qq157 qq92 :); have qq159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ qq138 qq156 _ (@HeckeWeil.Money.payRight 10000 _ qq126 _ _
       (@HeckeWeil.Money.payRight 10000 _ _ _ _ qq121))) (@HeckeWeil.Money.payRight 10000 _ _ qq156 qq88 (@HeckeWeil.Money.payRight 10000 _ qq109 _ qq88 (@HeckeWeil.Money.payLeft 10000 _ _ _ qq88
       (HeckeWeil.Money.payLeaf 0 10000 qq88)))) qq87 :); have qq183 := (fun (qq101 : 0 < Param.g u) => have qq134 := (HeckeWeil.Money.DB.mulLogP _ _ (qq69 qq98 qq95 qq84 qq101 qq83) :);
       have qq135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq130 qq133 (HeckeWeil.Money.flipEq _ _ qq134) :); have qq147 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq120 qq124) (HeckeWeil.Money.stepLT _ _ _ qq135 qq146) :);
       have qq163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ qq156 qq106 (@HeckeWeil.Money.payLeft 10000 _ _ qq109 qq106 qq132)) (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq161)
       (@HeckeWeil.Money.Bridge.cmpLe _ qq3 qq106 (HeckeWeil.Money.Bridge.right qq3) _ qq5 qq76 (HeckeWeil.Money.Bridge.right qq5) (qq69 qq98 qq95 qq84 qq101 qq83) qq81) :); have qq176 := (HeckeWeil.Money.protectCut _ qq175
       (HeckeWeil.Money.stepTL _ _ _ qq101 qq86) :); have qq177 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ qq101 qq86) :); have qq178 := (qq73 qq100 qq99 qq94 qq91 qq90 qq85 qq177 qq93 qq92 qq82
       (HeckeWeil.Money.DB.logPosLe _ _ qq101 qq86) qq89 :); have qq179 := (HeckeWeil.Money.Bridge.cmpLe _ (HeckeWeil.Money.scale 2 qq5) _ qq169 _ _ _ qq170 qq176 qq178 :);
       have qq180 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq167 qq168 qq179 :); have qq181 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq158 qq159) (HeckeWeil.Money.stepLL _ _ _ qq163 qq180) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ qq147 qq181) :) :); (HeckeWeil.Money.refuteLt _ _ qq183 :)
     let qq191 := HeckeWeil.Money.scale 1 (Param.g u) + qq72
     let qq192 := HeckeWeil.Money.scale 40000000000 qq3 + HeckeWeil.Money.scale 40000000000 qq25
     let qq193 := HeckeWeil.Money.scale 0 qq70 + qq192
     let qq194 := qq191 + qq193
     have qq195 := HeckeWeil.Money.payScale 1 1 qq194 (qq191 + (qq71 + qq192)) qq70 (@HeckeWeil.Money.payRight 1 _ _ _ qq70 (@HeckeWeil.Money.payLeft 1 _ qq71 _ qq70 (@HeckeWeil.Money.payLeaf 0 1 qq70)))
     let qq196 := HeckeWeil.Money.scale 80000000000 qq5
     let qq197 := HeckeWeil.Money.scale 1 (Param.g u) + qq196
     have qq198 := HeckeWeil.Money.payScale 1 40000000000 qq194 (qq197 + qq193) qq5 (@HeckeWeil.Money.payLeft 40000000000 qq191 _ qq193 qq5 (@HeckeWeil.Money.payRight 40000000000 qq72 _ _ qq5
       (@HeckeWeil.Money.payLeaf 40000000000 40000000000 qq5)))
     let qq201 := HeckeWeil.Money.scale 0 (Param.g u) + qq196
     have qq202 := HeckeWeil.Money.payRight _ _ _ qq201 _ (@HeckeWeil.Money.payRight 40000000000 _ qq192 qq71 qq25 (@HeckeWeil.Money.payRight 40000000000 _ _ _ qq25 (@HeckeWeil.Money.payLeaf 0 40000000000 qq25)))
     have qq203 := HeckeWeil.Money.payLeaf 40000000000 40000000000 qq3
     let qq204 := HeckeWeil.Money.scale 0 qq25
     have qq205 := HeckeWeil.Money.payRight _ _ _ qq71 _ (HeckeWeil.Money.payLeft _ _ _ qq204 _ qq203)
     let qq208 := qq71 + (HeckeWeil.Money.scale 80000000000 qq3 + qq204)
     have qq209 := HeckeWeil.Money.payLeft _ _ _ qq196 _ (HeckeWeil.Money.payLeaf 0 1 (Param.g u))
     have qq211 := HeckeWeil.Money.payRight _ _ _ qq191 _ (@HeckeWeil.Money.payRight 40000000000 _ qq192 qq71 qq25 (@HeckeWeil.Money.payRight 40000000000 qq204 _ _ qq25 (@HeckeWeil.Money.payLeaf 0 40000000000 qq25)))
     have qq216 := fun (qq185 : qq71 = qq72) (qq186 : Param.g u = qq70) (qq187 : qq25 = qq3) (qq188 : 0 < Param.g u) (qq189 : qq5 ≤ qq25) => have qq199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq195 qq198
       (HeckeWeil.Money.weakenEq _ _ qq185) :); have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ qq197 qq193 _ (@HeckeWeil.Money.payLeft 1 _ _ qq196 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
       (@HeckeWeil.Money.payRight 1 qq193 _ _ qq70 (@HeckeWeil.Money.payLeft 1 _ qq71 qq192 qq70 (@HeckeWeil.Money.payLeaf 0 1 qq70))) (HeckeWeil.Money.weakenEq _ _ qq186) :); have qq206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq202
       (HeckeWeil.Money.payRight _ _ _ qq201 _ qq205) (HeckeWeil.Money.weakenEq _ _ qq187) :); have qq207 := (HeckeWeil.Money.stepLL _ _ _ qq199 (HeckeWeil.Money.stepLL _ _ _ qq200 qq206) :); have qq210 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payZero 1 (qq201 + qq208)) (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq209) qq188 :); have qq212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40000000000 qq191 qq197 _ qq5
       (@HeckeWeil.Money.payRight 40000000000 qq72 qq196 _ qq5 (@HeckeWeil.Money.payLeaf 40000000000 40000000000 qq5))) qq211 qq189 :); have qq215 := (fun (qq190 : qq3 ≤ 0) => have qq213 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 40000000000 _ _ _ qq3 _ (@HeckeWeil.Money.payRight 40000000000 _ qq208 qq197 qq3 qq205) (@HeckeWeil.Money.payZero 40000000000 _) qq190) qq212 :); have qq214 := (HeckeWeil.Money.stepLT _ _ _ qq207
       (HeckeWeil.Money.stepTL _ _ _ qq210 qq213) :); (HeckeWeil.Money.crash _ qq214 :) :); (HeckeWeil.Money.refuteLe _ _ qq215 :)
     have qq230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1782344430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1739000000 qq5)
     have qq231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1234918421476 1) _ qq230
     let qq232 := HeckeWeil.Money.scale 17390000 qq76
     let qq233 := HeckeWeil.Money.scale 17390000 (Real.log 1) + (HeckeWeil.Money.scale 17390000 qq74 + qq232)
     let qq234 := HeckeWeil.Money.scale 17390000 qq75
     let qq235 := HeckeWeil.Money.scale 17390000 qq78
     let qq236 := HeckeWeil.Money.scale 17390000 qq77 + qq235
     let qq237 := qq234 + qq236
     let qq238 := HeckeWeil.Money.scale 17390000 qq80
     let qq239 := qq238 + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     let qq240 := qq239 + (HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq241 := qq237 + qq240
     have qq242 := HeckeWeil.Money.payLeft _ _ _ qq241 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq231)
     let qq243 := HeckeWeil.Money.scale 0 qq5
     let qq244 := HeckeWeil.Money.scale 1234918421476 1 + (qq243 + HeckeWeil.Money.scale 1782344430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq245 := HeckeWeil.Money.scale 1739000000 qq5
     let qq246 := HeckeWeil.Money.scale 1234918421476 1 + (qq245 + HeckeWeil.Money.scale 1782344430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq233 + qq241
     have qq247 := HeckeWeil.Money.payScale 17390000 100 (qq244 + qq233 + qq241) qq246 qq5 qq242
     have qq248 := HeckeWeil.Money.payLeft _ _ _ qq232 _ (HeckeWeil.Money.payLeaf 17390000 17390000 qq74)
     have qq249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17390000 (Real.log 1)) _ qq248
     have qq250 := HeckeWeil.Money.payLeft _ _ _ qq241 _ (HeckeWeil.Money.payRight _ _ _ qq244 _ qq249)
     let qq252 := HeckeWeil.Money.scale 34780000 qq74
     let qq253 := qq252 + qq232
     let qq254 := HeckeWeil.Money.scale 17390000 (Real.log 1) + qq253
     have qq255 := HeckeWeil.Money.payRight _ _ _ (qq244 + qq254) _ (@HeckeWeil.Money.payLeft 17390000 _ qq237 qq240 qq75 (@HeckeWeil.Money.payLeft 17390000 _ qq234 qq236 qq75 (@HeckeWeil.Money.payLeaf 0 17390000 qq75)))
     have qq256 := HeckeWeil.Money.payRight _ _ _ qq252 _ (HeckeWeil.Money.payLeaf 0 17390000 qq76)
     let qq257 := qq252 + HeckeWeil.Money.scale 0 qq76
     have qq258 := HeckeWeil.Money.payRight 17390000 qq257 qq253 (HeckeWeil.Money.scale 17390000 (Real.log 1)) qq76 qq256
     let qq259 := HeckeWeil.Money.scale 0 qq75 + qq236
     let qq260 := qq259 + qq240
     have qq261 := HeckeWeil.Money.payLeft _ _ _ qq260 _ (HeckeWeil.Money.payRight _ _ _ qq244 _ qq258)
     have qq263 := HeckeWeil.Money.payLeft _ _ _ qq257 _ (HeckeWeil.Money.payLeaf 0 17390000 (Real.log 1))
     let qq264 := HeckeWeil.Money.scale 0 (Real.log 1) + qq257
     let qq265 := HeckeWeil.Money.scale 17390000 (Real.log 1) + qq257
     have qq266 := HeckeWeil.Money.payRight 17390000 qq264 qq265 qq244 (Real.log 1) qq263
     have qq269 := HeckeWeil.Money.payLeaf 0 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq238 _ qq269)
     let qq271 := qq244 + qq264
     have qq272 := HeckeWeil.Money.payRight _ _ _ qq271 _ (HeckeWeil.Money.payRight _ _ _ qq259 _ qq270)
     have qq273 := HeckeWeil.Money.payLeaf 17390000 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have qq274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq273
     let qq275 := qq238 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq276 := HeckeWeil.Money.payRight _ _ _ qq259 _ (HeckeWeil.Money.payRight _ _ _ qq275 _ qq274)
     let qq277 := qq275 + (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq278 := qq259 + qq277
     let qq279 := qq271 + qq278
     have qq280 := HeckeWeil.Money.payScale 17390000 1 (qq271 + (qq259 + (qq275 + (HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))))) qq279 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) (HeckeWeil.Money.payRight _ _ _ qq271 _ qq276)
     have qq281 := HeckeWeil.Money.payLeaf 17390000 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))
     have qq282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq281
     have qq283 := HeckeWeil.Money.payRight _ _ _ qq259 _ (HeckeWeil.Money.payRight _ _ _ qq275 _ qq282)
     have qq284 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq280 (HeckeWeil.Money.payRight _ _ _ qq271 _ qq283)
     have qq286 := HeckeWeil.Money.payLeaf 1782344430000 208680000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1234918421476 1) _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq286)
     have qq288 := HeckeWeil.Money.payLeft _ _ _ qq278 _ (HeckeWeil.Money.payLeft _ _ _ qq264 _ qq287)
     let qq289 := qq243 + HeckeWeil.Money.scale 1782553110000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq290 := HeckeWeil.Money.scale 1234918421476 1 + qq289
     have qq291 := HeckeWeil.Money.payScale 17390000 12 qq279 (qq290 + qq264 + qq278) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq288
     have qq292 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq291 (@HeckeWeil.Money.payLeft 17390000 _ _ qq278 _ (@HeckeWeil.Money.payRight 17390000 qq264 qq265 qq290 _ qq263))
     have qq294 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payLeaf 0 17390000 qq77)
     have qq295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq75) _ qq294
     let qq296 := qq290 + qq265
     have qq297 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payLeft _ _ _ qq277 _ qq295)
     let qq298 := HeckeWeil.Money.scale 0 qq77
     let qq299 := qq298 + qq235
     have qq300 := HeckeWeil.Money.payLeft _ _ _ qq299 _ (HeckeWeil.Money.payLeaf 0 17390000 qq75)
     have qq301 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payLeft _ _ _ qq277 _ qq300)
     have qq302 := HeckeWeil.Money.payRight _ _ _ qq298 _ (HeckeWeil.Money.payLeaf 17390000 17390000 qq78)
     let qq303 := qq298 + HeckeWeil.Money.scale 34780000 qq78
     have qq304 := HeckeWeil.Money.payRight 17390000 qq299 qq303 qq234 qq78 qq302
     have qq305 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payLeft _ _ _ qq277 _ qq304)
     have qq308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))) _ (HeckeWeil.Money.payLeaf 0 17390000 qq80)
     have qq309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq308
     let qq310 := qq234 + qq303
     have qq311 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payRight _ _ _ qq310 _ qq309)
     let qq312 := HeckeWeil.Money.scale 0 qq80
     have qq313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq312 _ qq269)
     have qq314 := HeckeWeil.Money.payRight _ _ _ qq296 _ (HeckeWeil.Money.payRight _ _ _ qq310 _ qq313)
     have qq315 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq314 (@HeckeWeil.Money.payLeft 17390000 qq296 _ _ qq76 (@HeckeWeil.Money.payRight 17390000 qq265 qq254 qq290 qq76 qq258))
     let qq317 := qq312 + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq318 := qq310 + qq317
     have qq319 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (@HeckeWeil.Money.payLeft 1234918421476 _ qq290 qq254 _ (@HeckeWeil.Money.payLeft 1234918421476 _ _ qq289 _ (@HeckeWeil.Money.payLeaf 0 1234918421476 _)))
     let qq320 := HeckeWeil.Money.scale 0 1 + qq289 + qq254 + qq318
     have qq321 := HeckeWeil.Money.payScale 178173196 6931 qq320 (qq290 + qq254 + qq318) 1 qq319
     have qq322 := HeckeWeil.Money.payLeaf 1782553110000 1781731960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq322)
     have qq324 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payLeft _ _ _ qq254 _ qq323)
     let qq325 := HeckeWeil.Money.scale 0 1 + (qq243 + HeckeWeil.Money.scale 3564285070000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq254 + qq318
     have qq326 := HeckeWeil.Money.payScale 178173196 10000 qq320 qq325 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq324
     have qq328 := HeckeWeil.Money.payLeaf 1782810140000 1781474930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq328)
     have qq330 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payLeft _ _ _ qq254 _ qq329)
     let qq331 := qq243 + HeckeWeil.Money.scale 1782810140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq332 := HeckeWeil.Money.scale 0 1 + qq331 + qq254 + qq318
     have qq333 := HeckeWeil.Money.payScale 178147493 10000 qq332 qq325 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq330
     have qq334 := HeckeWeil.Money.payLeft _ _ _ qq331 _ (HeckeWeil.Money.payLeaf 0 1234918421476 1)
     have qq335 := HeckeWeil.Money.payLeft _ _ _ qq318 _ (HeckeWeil.Money.payLeft _ _ _ qq254 _ qq334)
     let qq336 := HeckeWeil.Money.scale 1234918421476 1 + qq331
     have qq337 := HeckeWeil.Money.payScale 178147493 6932 qq332 (qq336 + qq254 + qq318) 1 qq335
     let qq340 := qq336 + qq233
     have qq341 := HeckeWeil.Money.payRight _ _ _ qq340 _ (@HeckeWeil.Money.payLeft 17390000 qq310 _ qq317 qq77 (@HeckeWeil.Money.payRight 17390000 qq303 _ qq234 qq77 (@HeckeWeil.Money.payLeft 17390000 qq298 _ _ qq77
       (HeckeWeil.Money.payLeaf 0 17390000 qq77))))
     have qq343 := HeckeWeil.Money.payRight _ _ _ qq340 _ (@HeckeWeil.Money.payLeft 17390000 qq237 _ qq317 qq78 (@HeckeWeil.Money.payRight 17390000 qq236 _ qq234 qq78 (@HeckeWeil.Money.payRight 17390000 qq235 _ _ qq78
       (HeckeWeil.Money.payLeaf 17390000 17390000 qq78))))
     have qq344 := HeckeWeil.Money.payRight _ _ _ qq340 _ (@HeckeWeil.Money.payRight 17390000 qq317 _ qq237 qq80 (@HeckeWeil.Money.payLeft 17390000 _ qq239 _ qq80 (@HeckeWeil.Money.payLeft 17390000 qq312 qq238 _ qq80
       (HeckeWeil.Money.payLeaf 0 17390000 qq80))))
     have qq346 := HeckeWeil.Money.payLeaf 1781940640000 869500000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1234918421476 1) _ (HeckeWeil.Money.payRight _ _ _ qq243 _ qq346)
     let qq348 := qq237 + (qq239 + (HeckeWeil.Money.scale 34780000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 17390000 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))))
     have qq349 := HeckeWeil.Money.payLeft _ _ _ qq348 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq347)
     have qq350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1781940640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1739000000 qq5)
     have qq351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1234918421476 1) _ qq350
     have qq352 := HeckeWeil.Money.payLeft _ _ _ qq348 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq351)
     let qq353 := HeckeWeil.Money.scale 1234918421476 1 + (qq245 + HeckeWeil.Money.scale 1781940640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq233
     let qq354 := qq353 + qq348
     have qq355 := HeckeWeil.Money.payScale 869500000 2 (HeckeWeil.Money.scale 1234918421476 1 + (qq243 + HeckeWeil.Money.scale 1781940640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq233 + qq348) qq354 qq5 qq352
     have qq357 := HeckeWeil.Money.payRight _ _ _ qq353 _ (@HeckeWeil.Money.payRight 17390000 qq240 _ qq237 _ (@HeckeWeil.Money.payRight 17390000 _ _ qq239 _ qq274))
     let qq358 := qq353 + qq241
     have qq359 := HeckeWeil.Money.payScale 10000 1739 qq358 qq354 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) qq357
     have qq360 := HeckeWeil.Money.payLeaf 1781940640000 403790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1234918421476 1) _ (HeckeWeil.Money.payRight _ _ _ qq245 _ qq360)
     have qq362 := HeckeWeil.Money.payLeft _ _ _ qq241 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq361)
     have qq363 := HeckeWeil.Money.payScale 10000 40379 qq358 qq246 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq362
     have qq368 := fun (qq217 : qq74 = HeckeWeil.Money.scale 100 qq5) (qq218 : qq75 = -qq76) (qq219 : Real.log 1 = 0) (qq220 : Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)) (qq221 : Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq222 : qq77 = qq79) (qq223 : qq80 = Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) + qq76) (qq224 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq225 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq226 : qq74 < qq77) (qq227 : qq78 ≤ qq80) (qq228 : HeckeWeil.Money.scale 1739
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) => have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq247 qq250 (HeckeWeil.Money.flipEq _ _ qq217) :);
       have qq262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq255 (HeckeWeil.Money.payNeg _ _ _ _ qq261) (HeckeWeil.Money.weakenEq _ _ qq218) :); have qq267 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq260 _ qq266)
       (@HeckeWeil.Money.payZero 17390000 _) (HeckeWeil.Money.weakenEq _ _ qq219) :); have qq268 := (HeckeWeil.Money.stepLL _ _ _ qq251 (HeckeWeil.Money.stepLL _ _ _ qq262 qq267) :);
       have qq285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq272 qq284 (@HeckeWeil.Money.weakenEq _ _ qq220) :); have qq293 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq271 _ qq283) qq292
       (@HeckeWeil.Money.weakenEq _ _ qq221) :); have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq297 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq301 qq305) (HeckeWeil.Money.weakenEq _ _ qq222) :);
       have qq307 := (HeckeWeil.Money.stepLL _ _ _ qq285 (HeckeWeil.Money.stepLL _ _ _ qq293 qq306) :); have qq316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq311 qq315 (@HeckeWeil.Money.weakenEq qq80 _ qq223) :);
       have qq327 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq321 qq326 qq224 :); have qq338 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq333 qq337 qq225 :); have qq339 := (HeckeWeil.Money.stepLT _ _ _ qq316
       (HeckeWeil.Money.stepTT _ _ _ qq327 qq338) :); have qq342 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 17390000 _ _ qq318 qq74 (@HeckeWeil.Money.payRight 17390000 qq233 qq254 qq336 qq74 qq249)) qq341 qq226 :);
       have qq345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq343 qq344 qq227 :); have qq364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq359 qq363 qq228 :); have qq367 := (fun (qq229 : Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0) < HeckeWeil.Money.scale 2 qq5) => have qq356 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq349 qq355 qq229 :); have qq365 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq342 qq345)
       (HeckeWeil.Money.stepTL _ _ _ qq356 qq364) :); have qq366 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq268 qq307) (HeckeWeil.Money.stepTT _ _ _ qq339 qq365) :); (HeckeWeil.Money.crash _ qq366 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq367 :)
     have qq369 := HeckeWeil.Money.stepTL _ _ _ qq39 (HeckeWeil.Money.flipEq _ _ qq44)
     have qq371 := HeckeWeil.Money.DB.logPosLe _ _ qq369 (HeckeWeil.Money.weakenEq _ _ qq44)
     have qq372 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
     have qq373 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
     have qq374 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq372 qq373) (HeckeWeil.Money.NormLemma.rr qq5)
     have qq375 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
     have qq376 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast Param.B * Param.h u) _ _ (HeckeWeil.Money.NormLemma.rr (Param.g u)) qq374
     have qq377 := HeckeWeil.Money.Translate.yes _ _ qq376 (Param.g_eq u)
     have qq378 := HeckeWeil.Money.LogConst.powBound 9765624 1 1739 40379 rfl
     have qq379 := HeckeWeil.Money.LogConst.splitLog 4095 1 12 0 rfl
     have qq380 := HeckeWeil.Money.LogConst.splitLog 39999999999 9765624 1 4095 rfl
     have qq381 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq385 := fun (qq1 : ¬Param.g u / Param.h u ≤ Param.P u) => have qq67 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq66 qq1) :); have qq68 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.DB.evenNN qq4 50) qq67 :); have qq370 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq369) qq67 :); have qq382 := (HeckeWeil.Money.protectCut _ qq184 (HeckeWeil.Money.protectCut _ qq216)
       (HeckeWeil.Money.protectCut _ qq368) qq46 qq370 qq371 (HeckeWeil.Money.DB.rpLog _ _ _ qq37 qq38) (HeckeWeil.Money.DB.mulLogP _ _ qq68) (HeckeWeil.Money.weakenEq _ _ qq377) (@HeckeWeil.Money.DB.logPosLe _ qq2
       (@Real.exp_pos _) qq22) qq378 qq379 qq380 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq377 (@Real.log_exp _) qq381 (HeckeWeil.Money.DB.mulScale 39999999999 0 qq5) (Real.log_inv qq5)
       (HeckeWeil.Money.DB.powLog qq4 100) :); have qq383 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq59 qq68 qq382) :); (HeckeWeil.Money.badPair _ _ qq47 (HeckeWeil.Money.protectCut _ qq53 qq383) :)
     exact Classical.byContradiction qq385)
  | none =>
    rw [cell, root, m.law_f u (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := Real.log (Nat.cast (Param.r u))
                                 have qq3 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40000000001 qq2) _ (HeckeWeil.Money.payLeaf 1 1 (Param.g u))
                                 let qq4 := Param.g u + qq2
                                 let qq5 := HeckeWeil.Money.scale 0 qq4
                                 let qq6 := HeckeWeil.Money.NormLemma.qp 39999999999 0 * qq2
                                 let qq7 := HeckeWeil.Money.scale 1 qq6
                                 let qq8 := qq5 + qq7
                                 have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Param.g u)) _ (HeckeWeil.Money.payLeaf 40000000001 1 qq2)
                                 have qq10 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq8 _ qq3) (HeckeWeil.Money.payLeft _ _ _ qq8 _ qq9)
                                 have qq11 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr qq4)
                                 have qq12 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) qq10 qq11
                                 let qq13 := HeckeWeil.Money.scale 2 (Param.g u) + HeckeWeil.Money.scale 40000000002 qq2
                                 let qq14 := qq5 + HeckeWeil.Money.scale 0 qq6
                                 let qq15 := qq13 + qq14
                                 have qq16 := HeckeWeil.Money.payScale 1 1 qq15 (qq13 + qq8) qq6 (@HeckeWeil.Money.payRight 1 _ qq8 _ qq6 (@HeckeWeil.Money.payRight 1 _ qq7 qq5 qq6 (@HeckeWeil.Money.payLeaf 0 1 qq6)))
                                 let qq17 := HeckeWeil.Money.scale 80000000002 qq2
                                 have qq18 := HeckeWeil.Money.payScale 1 40000000000 qq15 (HeckeWeil.Money.scale 2 (Param.g u) + qq17 + qq14) qq2 (@HeckeWeil.Money.payLeft 40000000000 qq13 _ qq14 qq2
                                   (@HeckeWeil.Money.payRight 40000000000 _ _ _ qq2 (@HeckeWeil.Money.payLeaf 40000000002 40000000000 qq2)))
                                 have qq19 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulScale 39999999999 0 qq2)
                                 have qq20 := HeckeWeil.Money.stepLL _ _ _ qq12 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq16 qq18 qq19)
                                 have qq21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                 have qq22 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
                                 have qq23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq21 qq22) (HeckeWeil.Money.NormLemma.rr qq2)
                                 have qq24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
                                 have qq25 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast Param.B * Param.h u) _ _ (HeckeWeil.Money.NormLemma.rr (Param.g u)) qq23
                                 have qq26 := HeckeWeil.Money.Translate.yes _ _ qq25 (Param.g_eq u)
                                 have qq27 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payLeaf 1 1 (Param.g u))
                                 have qq28 := HeckeWeil.Money.payRight _ _ _ qq5 _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                                 have qq29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Param.g u) + qq17) _ qq28
                                 have qq30 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq27) qq29 (HeckeWeil.Money.weakenEq _ _ qq26)
                                 let qq32 := qq2⁻¹
                                 have qq36 := fun (qq31 : qq32 < 0) => have qq35 := (fun (qq33 : 0 ≤ qq2) => have qq34 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq2) qq33 :); (HeckeWeil.Money.absurdLe _ _ qq34 qq31 :) :);
                                   (HeckeWeil.Money.refuteLe _ _ qq35 :)
                                 let qq39 := qq32 * qq4
                                 have qq46 := fun (qq41 : qq39 < 0) (qq42 : 0 ≤ qq32) => have qq45 := (fun (qq43 : 0 ≤ qq4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq42 qq43) qq41 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq45 :)
                                 have qq51 := fun (qq47 : 0 ≤ qq32) => have qq50 := (fun (qq48 : qq2 < 0) => have qq49 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq2) qq48 :); (HeckeWeil.Money.absurdLt _ _ qq49 qq47 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ qq50 :)
                                 have qq56 := fun (qq37 : qq6 ≤ Param.g u) (qq38 : qq39 < 0) => have qq55 := (fun (qq40 : 0 ≤ qq32) => have qq52 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq2)
                                   (HeckeWeil.Money.protectCut _ qq51 qq40) :); have qq53 := (HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.stepLL _ _ _ qq52 qq37) (HeckeWeil.Money.protectCut _ qq51 qq40) :); (HeckeWeil.Money.badPair _ _
                                   (HeckeWeil.Money.protectCut _ qq46 qq38 qq40) qq53 :) :); (HeckeWeil.Money.refuteLe _ _ qq55 :)
                                 have qq57 := HeckeWeil.Money.Translate.rdiv (Param.g u + Param.h u) (Param.h u)
                                 have qq58 := HeckeWeil.Money.NormLemma.tr _ (qq4 * qq32) _ qq57 (HeckeWeil.Money.NormLemma.ticomm qq4 qq32)
                                 have qq59 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq58
                                 have qq62 := HeckeWeil.Money.payLeaf 40000000001 40000000001 qq2
                                 have qq63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Param.g u)) _ qq62
                                 let qq64 := HeckeWeil.Money.scale 1 (Param.g u) + HeckeWeil.Money.scale 40000000001 qq2
                                 let qq65 := qq64 + qq8
                                 have qq72 := fun (qq67 : qq39 < 0) (qq68 : qq32 ≤ 0) => have qq71 := (fun (qq69 : qq4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBB _ _ qq68 qq69) qq67 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq71 :)
                                 have qq74 := HeckeWeil.Money.payLeft _ _ _ qq7 _ (HeckeWeil.Money.payLeaf 0 1 qq4)
                                 have qq78 := fun (qq1 : ¬0 ≤ (Param.g u + Param.h u) / Param.h u) => have qq60 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq59 qq1) :); have qq61 := (HeckeWeil.Money.protectCut _ qq56
                                   (HeckeWeil.Money.flipEq _ _ qq26) qq60 :); have qq66 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq8 _ qq63) (HeckeWeil.Money.payZero 40000000001 qq65)
                                   (HeckeWeil.Money.protectCut _ qq36 qq61) :); have qq73 := (HeckeWeil.Money.protectCut _ qq72 qq60 (HeckeWeil.Money.relax _ _ qq61) :); have qq75 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                   (HeckeWeil.Money.payZero 1 qq65) (HeckeWeil.Money.payRight _ _ _ qq64 _ qq74) qq73 :); have qq76 := (HeckeWeil.Money.stepLT _ _ _ qq30 (HeckeWeil.Money.stepTT _ _ _ qq66 qq75) :);
                                   (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq20 qq76) :)
                                 exact Classical.byContradiction qq78))]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast u.t
     let qq3 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq2
     let qq4 : ℝ := Nat.cast (Param.r u)
     let qq5 := Real.log qq4
     have qq14 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq7 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq6 :);
       have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq7 :); have qq13 := (fun (qq8 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq11 := (HeckeWeil.Money.stepTL _ _ _ qq10
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq8) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ qq9 qq11) :) :); (HeckeWeil.Money.refuteLe _ _ qq13 :)
     have qq15 := HeckeWeil.Money.protectCut _ qq14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq17
     have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ qq18 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq19
     have qq21 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq20) (HeckeWeil.Money.NormLemma.rr qq2)
     have qq22 := HeckeWeil.Money.Translate.yes _ _ qq21 (Param.t_big u)
     have qq23 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq22
     let qq25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq2)
     have qq28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq25) _ (HeckeWeil.Money.payLeaf 0 1 qq3)
     let qq29 := HeckeWeil.Money.scale 1 qq5
     have qq30 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq3) _ (HeckeWeil.Money.payLeaf 1 1 qq25)
     have qq35 := fun (qq24 : qq25 = qq3) (qq26 : qq25 ≤ qq5) => have qq31 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq29 _ qq28) (HeckeWeil.Money.payRight _ _ _ qq29 _ qq30) (HeckeWeil.Money.flipEq _ _ qq24) :);
       have qq34 := (fun (qq27 : qq5 < qq3) => have qq32 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq25 qq5 (HeckeWeil.Money.payRight _ _ _ qq29 _ qq30) (@HeckeWeil.Money.payLeft 1 qq29 _ _ qq5
       (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq26) (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq3 (@HeckeWeil.Money.payLeft 1 qq29 _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) (HeckeWeil.Money.payRight _ _ _ qq29 _ qq28) qq27) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq31 qq32) :) :); (HeckeWeil.Money.refuteLt _ _ qq34 :)
     have qq36 := HeckeWeil.Money.NormLemma.ticomm qq2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq37 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq38 := HeckeWeil.Money.DB.rpPos _ qq2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq39 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq2)
     have qq40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq39
     have qq41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq40
     have qq42 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq41
     have qq43 := HeckeWeil.Money.Translate.yes _ _ qq42 (Param.r_eq u)
     have qq44 := HeckeWeil.Money.DB.logPosLe _ _ qq38 (HeckeWeil.Money.flipEq _ _ qq43)
     have qq45 := HeckeWeil.Money.protectCut _ qq35 (HeckeWeil.Money.DB.rpLog _ _ _ qq36 qq37) qq44
     have qq46 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq3) _ _ _ (HeckeWeil.Money.Bridge.right qq5) (HeckeWeil.Money.DB.mulPP _ _ qq15 qq23) qq45
     let qq48 := qq5⁻¹
     have qq52 := fun (qq47 : qq48 ≤ 0) => have qq51 := (fun (qq49 : 0 < qq5) => have qq50 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq5) qq49 :); (HeckeWeil.Money.absurdLt _ _ qq50 qq47 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq51 :)
     let qq54 := Param.g u + qq5
     let qq55 := qq48 * qq54
     have qq60 := fun (qq53 : 0 < qq55) (qq56 : qq54 ≤ 0) => have qq59 := (fun (qq57 : 0 ≤ qq48) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq57 qq56) qq53 :); (HeckeWeil.Money.refuteLe _ _ qq59 :)
     have qq61 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq62 := HeckeWeil.Money.NormLemma.tr _ _ _ qq61 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
     have qq63 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq62
     have qq64 := HeckeWeil.Money.Translate.rdiv (Param.g u + Param.h u) (Param.h u)
     have qq65 := HeckeWeil.Money.NormLemma.tr _ (qq54 * qq48) _ qq64 (HeckeWeil.Money.NormLemma.ticomm qq54 qq48)
     have qq66 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ qq65 qq63
     let qq71 := HeckeWeil.Money.NormLemma.qp 39999999999 0 * qq5
     let qq72 := HeckeWeil.Money.scale 1 qq71
     let qq73 := HeckeWeil.Money.scale 40000000000 qq5
     let qq74 := HeckeWeil.Money.scale 2 qq71
     let qq76 := Real.log (qq4 ^ 100)
     let qq77 := Real.log qq48
     let qq78 := Real.log qq5
     let qq79 := Real.log qq55
     let qq80 := Real.log qq54
     let qq81 := qq77 + qq80
     let qq82 := Real.log qq71
     let qq89 := Real.log qq2
     have qq106 := HeckeWeil.Money.payLeaf 0 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756959232000 qq5
     have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 185717163036374523467336139350337559991041392640000000000000000000000000000000000000000000000000000018571716303637452346733613935033755999104139264 1) _ qq106
     have qq108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq107
     let qq109 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq76
     let qq110 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999952653609640005794447616567502369051166673731584 qq78
     let qq111 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq77
     let qq112 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq79
     let qq113 := qq111 + qq112
     let qq114 := qq110 + qq113
     let qq115 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log 1) + qq109 + qq114
     let qq116 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq80
     let qq117 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq82
     let qq118 := qq116 + qq117
     let qq119 := qq118 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     let qq120 := Real.log qq3
     let qq121 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 qq120
     let qq122 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 qq89
     let qq123 := qq121 + qq122
     let qq124 := qq123 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))))
     let qq125 := qq119 + qq124
     have qq126 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq115 _ qq108)
     let qq127 := HeckeWeil.Money.scale 0 qq5
     let qq128 := HeckeWeil.Money.scale 185717163036374523467336139350337559991041392640000000000000000000000000000000000000000000000000000018571716303637452346733613935033755999104139264 1 + qq127 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq129 := HeckeWeil.Money.scale 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756959232000 qq5
     let qq130 := HeckeWeil.Money.scale 185717163036374523467336139350337559991041392640000000000000000000000000000000000000000000000000000018571716303637452346733613935033755999104139264 1 + qq129 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq115 + qq125
     have qq131 := HeckeWeil.Money.payScale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 100 (qq128 + qq115 + qq125) qq130 qq5 qq126
     have qq132 := HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq76
     have qq133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log 1)) _ qq132
     have qq134 := HeckeWeil.Money.payRight _ _ _ qq128 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq133)
     let qq136 := HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640 qq76
     let qq137 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log 1) + qq136
     have qq138 := HeckeWeil.Money.payRight _ _ _ qq137 _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq113 qq110 qq77
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq111 qq112 qq77
       (@HeckeWeil.Money.payLeaf 0 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq77)))
     have qq139 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq138)
     have qq140 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq78
     let qq141 := HeckeWeil.Money.scale 0 qq77
     let qq142 := qq141 + qq112
     have qq143 := HeckeWeil.Money.payRight _ _ _ qq137 _ (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq140)
     have qq144 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq143)
     have qq146 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 185717163036374523467336139350337559991041392640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq146)
     let qq148 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 qq78
     let qq149 := qq148 + qq142
     let qq150 := qq137 + qq149
     have qq151 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq147)
     let qq152 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 1 + qq127
     let qq153 := qq152 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq154 := qq153 + qq150
     let qq155 := qq154 + qq125
     have qq156 := HeckeWeil.Money.payScale 18571716303637452346733613935033755999104139264 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq155 (qq128 + qq150 + qq125) 1 qq151
     have qq157 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq157
     have qq159 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq158)
     have qq160 := HeckeWeil.Money.payScale 18571716303637452346733613935033755999104139264 1 qq155 (qq152 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq150 + qq125) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq159)
     have qq162 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 18571716303637452346733613935033755999104139264 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq163 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq162
     have qq164 := HeckeWeil.Money.payRight _ _ _ qq119 _ (HeckeWeil.Money.payRight _ _ _ qq123 _ qq163)
     have qq167 := HeckeWeil.Money.payRight _ _ _ qq153 _
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999915510177032730889754149339632301539168465453056 _ qq137 qq149 _
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999915510177032730889754149339632301539168465453056 _ _ qq136 _
       (@HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999915510177032730889754149339632301539168465453056 _)))
     let qq168 := qq123 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))))
     have qq169 := HeckeWeil.Money.payLeft _ _ _ (qq119 + qq168) _ qq167
     have qq171 := HeckeWeil.Money.payLeaf 0 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq172 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq171
     have qq173 := HeckeWeil.Money.payLeft _ _ _ qq168 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq172)
     let qq174 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log 1) + qq136 + qq149
     let qq175 := qq153 + qq174
     have qq176 := HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have qq177 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq176
     have qq178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq177
     let qq179 := qq118 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq180 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq123 _ qq178)
     let qq181 := qq123 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))))
     let qq182 := qq179 + qq181
     let qq183 := qq175 + qq182
     have qq184 := HeckeWeil.Money.payScale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 1 (qq175 + (qq179 + qq168)) qq183 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) (HeckeWeil.Money.payRight _ _ _ qq175 _ qq180)
     have qq185 := HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))
     have qq186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq185
     have qq187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq186
     have qq188 := HeckeWeil.Money.payRight _ _ _ qq179 _ (HeckeWeil.Money.payRight _ _ _ qq123 _ qq187)
     have qq189 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq184 (HeckeWeil.Money.payRight _ _ _ qq175 _ qq188)
     have qq191 := HeckeWeil.Money.payLeaf 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000 88762655411326798194421266348576737958297599999999999999999999999999999999999999999999999999999999208982720036420105210595442808023542010835107840
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq191
     have qq193 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq192)
     let qq194 := qq152 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 356675469947354673940722679144793645042892799999999999999999999999999999999999999999999999999999999235774001490022892785225584087645232719294627840
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq195 := HeckeWeil.Money.payScale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 12 qq183 (qq194 + qq174 + qq182) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq193)
     have qq196 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log 1)
     have qq197 := HeckeWeil.Money.payLeft _ _ _ qq149 _ (HeckeWeil.Money.payLeft _ _ _ qq136 _ qq196)
     have qq198 := HeckeWeil.Money.payLeft _ _ _ qq182 _ (HeckeWeil.Money.payRight _ _ _ qq194 _ qq197)
     have qq200 := HeckeWeil.Money.payLeaf 0 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq79
     have qq201 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payRight _ _ _ qq141 _ qq200)
     let qq202 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999952653609640005794447616567502369051166673731584 (Real.log 1) + qq136
     have qq203 := HeckeWeil.Money.payRight _ _ _ qq194 _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq201)
     have qq204 := HeckeWeil.Money.payLeaf 0 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq77
     let qq205 := HeckeWeil.Money.scale 0 qq79
     have qq206 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payLeft _ _ _ qq205 _ qq204)
     have qq207 := HeckeWeil.Money.payRight _ _ _ qq194 _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq206)
     have qq208 := HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq80
     have qq209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq208)
     let qq210 := qq111 + qq205
     let qq211 := qq194 + (qq202 + (qq148 + qq210))
     have qq212 := HeckeWeil.Money.payRight _ _ _ qq211 _ (HeckeWeil.Money.payLeft _ _ _ qq181 _ qq209)
     have qq213 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq207) qq212
     have qq215 := HeckeWeil.Money.payLeaf 0 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq82
     let qq216 := HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640 qq80
     have qq217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq216 _ qq215)
     have qq218 := HeckeWeil.Money.payRight _ _ _ qq211 _ (HeckeWeil.Money.payLeft _ _ _ qq181 _ qq217)
     let qq219 := HeckeWeil.Money.scale 0 qq82
     let qq220 := qq216 + qq219
     let qq221 := qq220 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq222 := HeckeWeil.Money.payLeft _ _ _ (qq221 + qq181) _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq194 qq78
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq202 qq78
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq148 qq110 qq210 qq78 qq140)))
     have qq223 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq211 _
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq181 _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ _ _ qq172))) qq222
     have qq228 := fun (qq224 : 0 < qq48) => have qq227 := (fun (qq225 : qq5 ≤ 0) => have qq226 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq5) qq225 :); (HeckeWeil.Money.absurdLe _ _ qq226 qq224 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq227 :)
     have qq234 := fun (qq229 : 0 < qq55) (qq230 : 0 ≤ qq54) => have qq233 := (fun (qq231 : qq48 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq231 qq230) qq229 :); (HeckeWeil.Money.refuteLe _ _ qq233 :)
     have qq241 := HeckeWeil.Money.payLeaf 0 18571716303637452346733613935033755999104139264 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0))) _ qq241
     let qq243 := HeckeWeil.Money.scale 0 qq89
     have qq244 := HeckeWeil.Money.payLeft _ _ _ (qq121 + qq243 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq220 _ qq242)
     let qq245 := qq202 + (qq110 + qq210)
     let qq246 := qq194 + qq245
     have qq247 := HeckeWeil.Money.payLeaf 0 18571716303637452346733613935033755999104139264 qq89
     have qq248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq121 _ qq247)
     have qq249 := HeckeWeil.Money.payRight _ _ _ qq246 _ (HeckeWeil.Money.payRight _ _ _ qq221 _ qq248)
     have qq250 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq246 _ qq244) qq249
     have qq251 := HeckeWeil.Money.payLeaf 18571716303637452346733613935033755999104139264 18571716303637452346733613935033755999104139264 qq120
     let qq252 := HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 qq120
     have qq253 := HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 qq121 qq252 qq243 qq120 qq251
     have qq254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))) _ qq253
     let qq255 := qq220 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq256 := HeckeWeil.Money.payRight _ _ _ qq246 _ (HeckeWeil.Money.payRight _ _ _ qq255 _ qq254)
     let qq260 := qq252 + qq243
     let qq261 := qq255 + (qq260 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))))
     let qq262 := qq246 + qq261
     have qq263 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1739 qq262
       (qq246 + (qq255 + (qq260 + (HeckeWeil.Money.scale 37143432607274904693467227870067511998208278528 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 14793775901887799699070211058096122993049599999999999999999999999999999999999999999999999999999999868163786672736684201765907134670590335139184640
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq246 _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ qq255 _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ _ _ _ qq178)))
     have qq264 := HeckeWeil.Money.payLeaf 356675469947354673940722679144793645042892799999999999999999999999999999999999999999999999999999999235774001490022892785225584087645232719294627840 171753271173757177702345040918592107629772799999999999999999999999999999999999999999999999999999998469403548607945535187781933349874573646516715520
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq264
     have qq266 := HeckeWeil.Money.payLeft _ _ _ qq245 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq265)
     let qq267 := qq152 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 528428741121111851643067720063385752672665599999999999999999999999999999999999999999999999999999997705177550097968427973007517437519806365811343360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq268 := qq267 + qq245
     have qq269 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 40379 qq262 (qq268 + qq261) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq261 _ qq266)
     have qq271 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq252 _ qq247)
     have qq272 := HeckeWeil.Money.payRight _ _ _ qq268 _ (HeckeWeil.Money.payRight _ _ _ qq255 _ qq271)
     let qq274 := qq255 + (qq252 + qq122 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))))
     have qq275 := HeckeWeil.Money.payLeft _ _ _ qq274 _
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq245 qq267 qq76
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq202 _ qq76
       (@HeckeWeil.Money.payRight 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq109 qq136 _ qq76 qq132)))
     have qq276 := HeckeWeil.Money.payRight _ _ _ qq110 _ (HeckeWeil.Money.payRight _ _ _ qq111 _ qq200)
     let qq277 := HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999952653609640005794447616567502369051166673731584 (Real.log 1) + qq109
     have qq278 := HeckeWeil.Money.payRight _ _ _ qq267 _ (HeckeWeil.Money.payRight _ _ _ qq277 _ qq276)
     have qq280 := HeckeWeil.Money.payLeaf 0 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756904654631 qq5
     have qq281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 1) _ qq280
     have qq282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 528428741121111851643067720063385752672665599999999999999999999999999999999999999999999999999999997705177550097968427973007517437519806365811343360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq281
     let qq283 := qq277 + qq114
     have qq284 := HeckeWeil.Money.payLeft _ _ _ qq274 _ (HeckeWeil.Money.payLeft _ _ _ qq283 _ qq282)
     let qq288 := HeckeWeil.Money.scale 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756904654631 qq5
     let qq289 := HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264 1 + qq288
     let qq290 := qq289 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 528428741121111851643067720063385752672665599999999999999999999999999999999999999999999999999999997705177550097968427973007517437519806365811343360
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq291 := HeckeWeil.Money.payRight _ _ _ (qq290 + qq283) _ (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 qq124 _ qq255 qq120
       (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 qq123 _ _ qq120 (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 qq121 qq252 qq122 qq120 qq251)))
     have qq292 := HeckeWeil.Money.payRight _ _ _ qq290 _ (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 qq114 _ qq277 qq78
       (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 qq110 _ qq113 qq78
       (@HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999952653609640005794447616567502369051166673731584 18571716303637452346733613935033755999104139264 qq78)))
     have qq293 := HeckeWeil.Money.payLeft _ _ _ (qq255 + qq124) _ qq292
     let qq295 := qq277 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999971225325943643246794350181437402807165777870848 qq78 + qq113)
     let qq296 := qq290 + qq295
     have qq297 := HeckeWeil.Money.payRight _ _ _ qq296 _
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq255 qq124 qq80
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 _ qq220 _ qq80
       (@HeckeWeil.Money.payLeft 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 qq116 qq216 qq219 qq80 qq208)))
     have qq298 := HeckeWeil.Money.payLeaf 528428741121111851643067720063385752672665599999999999999999999999999999999999999999999999999999997705177550097968427973007517437519806365811343360 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq298
     have qq300 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payRight _ _ _ qq289 _ qq299)
     let qq301 := qq116 + qq219 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq124
     let qq302 := qq289 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190399999999999999999999999999999999999999999999999999999997639259443434336770073890471004855101533380935680
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295
     have qq303 := HeckeWeil.Money.payScale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 1 (qq296 + qq301) (qq302 + qq301) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq301 _ qq300)
     have qq304 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq215)
     have qq305 := HeckeWeil.Money.payRight _ _ _ qq302 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq304)
     let qq309 := HeckeWeil.Money.scale 0 1 + qq288 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq310 := HeckeWeil.Money.payRight _ _ _ qq309 _ (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 qq114 _ qq277 qq78
       (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 qq110 _ qq113 qq78
       (@HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999952653609640005794447616567502369051166673731584 18571716303637452346733613935033755999104139264 qq78)))
     let qq311 := qq118 + (HeckeWeil.Money.scale 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 (Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq124
     have qq312 := HeckeWeil.Money.payLeaf 0 18571716303637452346733613935033755999104139264 1
     have qq313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq288 _ qq312)
     have qq314 := HeckeWeil.Money.payLeft _ _ _ qq311 _ (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq313)
     have qq315 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq311 _ qq310) qq314
     have qq316 := HeckeWeil.Money.payLeaf 535825629072055751492602825592433814169190399999999999999999999999999999999999999999999999999999997639259443434336770073890471004855101533380935680 2377179686865593900381902583684320767885329825792
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq316
     have qq318 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payRight _ _ _ qq289 _ qq317)
     let qq319 := qq302 + qq311
     have qq320 := HeckeWeil.Money.payScale 18571716303637452346733613935033755999104139264 128 qq319 (qq289 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq295 + qq311) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq311 _ qq318)
     have qq321 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq315 (HeckeWeil.Money.payNeg _ _ _ _ qq320)
     have qq322 := HeckeWeil.Money.payScale 54577369 340282366920938463463374607431768211456 (qq309 + qq283 + qq311) qq319 (qq78 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq321
     have qq323 := HeckeWeil.Money.payLeaf 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756904654631 54577369 qq5
     have qq324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq323
     have qq325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq324
     have qq326 := HeckeWeil.Money.payLeft _ _ _ qq311 _ (HeckeWeil.Money.payLeft _ _ _ qq283 _ qq325)
     let qq329 := HeckeWeil.Money.scale 0 1 + qq129
     let qq330 := qq329 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq331 := HeckeWeil.Money.payRight _ _ _ qq330 _ (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 _ qq277 qq114 _ (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 _ _ qq109 _
       (@HeckeWeil.Money.payLeaf 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999934081893336368342100882953567335295167569592320 18571716303637452346733613935033755999104139264 _)))
     have qq332 := HeckeWeil.Money.payLeaf 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000016439130299930670455793054689175869418710761472 37143432607274904693467227870067511998208278528
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq332
     have qq334 := HeckeWeil.Money.payLeft _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq329 _ qq333)
     let qq335 := qq329 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 535825629072055751492602825592433814169190400000000000000000000000000000000000000000000000000000000053582562907205575149260282559243381416919040000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq115
     have qq336 := HeckeWeil.Money.payScale 18571716303637452346733613935033755999104139264 2 (qq330 + qq115 + qq311) (qq335 + qq311) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq311 _ qq334)
     have qq337 := HeckeWeil.Money.payRight _ _ _ qq335 _ (@HeckeWeil.Money.payLeft 18571716303637452346733613935033755999104139264 _ qq119 qq124 _
       (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 _ _ qq118 _ qq242))
     have qq338 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq342 := HeckeWeil.Money.payLeaf 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq342
     have qq344 := HeckeWeil.Money.payLeft _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq329 _ qq343)
     let qq345 := qq329 + (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq115 + qq125
     have qq346 := HeckeWeil.Money.payScale 26791281453602787574630141279621690708459520000000000000000000000000000000000000000000000000000000002679128145360278757463014127962169070845952 10000 qq345 (qq335 + qq125) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq344)
     have qq347 := HeckeWeil.Money.payLeaf 0 185717163036374523467336139350337559991041392640000000000000000000000000000000000000000000000000000018571716303637452346733613935033755999104139264 1
     have qq348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18571716303637452346733613935033755999104139264
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 267912814536027875746301412796216907084595200000000000000000000000000000000000000000000000000000000026791281453602787574630141279621690708459520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq347)
     have qq349 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq115 _ qq348)
     have qq350 := HeckeWeil.Money.payScale 26791281453602787574630141279621690708459520000000000000000000000000000000000000000000000000000000002679128145360278757463014127962169070845952 6932 qq345 qq130 1 qq349
     have qq356 := fun (qq69 : qq25 = qq3 → 0 < qq5 → qq5 ≤ qq25 → 0 < qq3) (qq70 : qq54 = qq54 → qq72 = qq73 → Param.g u = qq71 → 0 < qq5 → qq54 < qq74)
       (qq75 : qq76 = HeckeWeil.Money.scale 100 qq5 → qq77 = -qq78 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0) → Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → qq79 = qq81 → qq82 = Real.log
       (HeckeWeil.Money.NormLemma.qp 39999999999 0) + qq78 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 1739 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → qq76 < qq79 → 0 < qq5 → qq80 < HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq82 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq83 : qq3 ≤ qq5) (qq84 : qq76 < qq79) (qq85 : qq5 ≤ qq25) (qq86 : qq25 = qq3) (qq87 : qq79 = qq81)
       (qq88 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq89) (qq90 : 0 < qq55) (qq91 : HeckeWeil.Money.scale 1739 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq92 : Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq93 : Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)) (qq94 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq95 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq96 : Real.log 1 = 0) (qq97 : Param.g u = qq71) (qq98 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq99 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq100 : qq72 = qq73) (qq101 : qq54 = qq54) (qq102 : qq77 = -qq78) (qq103 : qq76 = HeckeWeil.Money.scale 100 qq5) (qq104 : @LT.lt ℝ _ 0 1) => have qq135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq131
       (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq134) (HeckeWeil.Money.flipEq _ _ qq103) :); have qq145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq139 (HeckeWeil.Money.payNeg _ _ _ _ qq144) (HeckeWeil.Money.weakenEq _ _ qq102) :);
       have qq161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq156 qq160 (@HeckeWeil.Money.flipEq _ _ qq99) :); have qq165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq159)
       (HeckeWeil.Money.payRight _ _ _ qq154 _ qq164) (@HeckeWeil.Money.flipEq _ _ qq98) :); have qq166 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq135 qq145) (HeckeWeil.Money.stepLL _ _ _ qq161 qq165) :);
       have qq170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq169 (@HeckeWeil.Money.payZero 7396887950943899849535105529048061496524799999999999999999999999999999999999999999999999999999999915510177032730889754149339632301539168465453056 _)
       (HeckeWeil.Money.weakenEq _ _ qq96) :); have qq190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq175 _ qq173) qq189 (@HeckeWeil.Money.weakenEq _ _ qq93) :); have qq199 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq175 _ qq188) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq195 qq198) (@HeckeWeil.Money.weakenEq _ _ qq92) :); have qq214 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq203) qq213 (HeckeWeil.Money.weakenEq _ _ qq87) :); have qq270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq263 qq269 qq91 :); have qq273 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 _ qq261 qq268 _ (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 _ _ qq255 _
       (@HeckeWeil.Money.payRight 18571716303637452346733613935033755999104139264 _ _ qq260 _ qq163))) qq272 qq88 :); have qq279 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq275 (HeckeWeil.Money.payLeft _ _ _ qq274 _ qq278) qq84 :);
       have qq351 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq346 qq350 qq94 :); have qq355 := (fun (qq105 : 0 < qq54) => have qq235 := (HeckeWeil.Money.protectCut _ qq234 qq90 (HeckeWeil.Money.relax _ _ qq105) :);
       have qq236 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq5) (HeckeWeil.Money.protectCut _ qq228 qq235) :); have qq237 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq236) :);
       have qq238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq218 qq223 qq237 :); have qq239 := (HeckeWeil.Money.stepLL _ _ _ qq199 (HeckeWeil.Money.stepLL _ _ _ qq214 qq238) :); have qq240 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq170 qq190) qq239 :); have qq257 := (qq69 qq86 (HeckeWeil.Money.protectCut _ qq228 qq235) qq85 :); have qq258 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq257) :);
       have qq259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq250 qq256 qq258 :); have qq285 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 739688795094389984953510552904806149652479999999999999999999999999999999999999999999999999999999993408189333636834210088295356733529516756904654631 _) qq284 (HeckeWeil.Money.protectCut _ qq228 qq235) :);
       have qq286 := (HeckeWeil.Money.stepLT _ _ _ qq273 (HeckeWeil.Money.stepTT _ _ _ qq279 qq285) :); have qq287 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq259 qq270) qq286 :);
       have qq294 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq291 qq293 (@HeckeWeil.Money.Bridge.cmpLe _ qq3 qq120 (HeckeWeil.Money.Bridge.right qq3) _ qq5 qq78 (HeckeWeil.Money.Bridge.right qq5) qq257 qq83) :);
       have qq306 := (qq70 qq101 qq100 qq97 (HeckeWeil.Money.protectCut _ qq228 qq235) :); have qq307 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq54) _ qq74 _ (@HeckeWeil.Money.Bridge.dyadic _ qq71 qq82
       (@HeckeWeil.Money.Bridge.right qq71) 1) qq105 qq306 :); have qq308 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq297 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq303 qq305) qq307 :); have qq327 := (HeckeWeil.Money.Bridge.tangent _ _ _
       (HeckeWeil.Money.Bridge.right qq5) 128 (HeckeWeil.Money.protectCut _ qq228 qq235) :); have qq328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq322 qq326 qq327 :); have qq339 := (qq75 qq103 qq102 qq96 qq93 qq92 qq87
       (HeckeWeil.Money.DB.mulLogP _ _ qq236) qq95 qq91 qq84 (HeckeWeil.Money.protectCut _ qq228 qq235) qq307 :); have qq340 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq338 2) qq104 qq339 :); have qq341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq311 _ qq331)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq336 qq337) qq340 :); have qq352 := (HeckeWeil.Money.stepLT _ _ _ qq328 (HeckeWeil.Money.stepLT _ _ _ qq341 qq351) :); have qq353 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq294 qq308) qq352 :); have qq354 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq166 qq240) (HeckeWeil.Money.stepTT _ _ _ qq287 qq353) :); (HeckeWeil.Money.crash _ qq354 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq355 :)
     have qq361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ (HeckeWeil.Money.payLeaf 0 1 qq25)
     have qq362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq25) _ (HeckeWeil.Money.payLeaf 1 1 qq3)
     have qq368 := fun (qq357 : qq25 = qq3) (qq358 : 0 < qq5) (qq359 : qq5 ≤ qq25) => have qq363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq29 _ qq361) (HeckeWeil.Money.payRight _ _ _ qq29 _ qq362)
       (HeckeWeil.Money.weakenEq _ _ qq357) :); have qq364 := (HeckeWeil.Money.stepLT _ _ _ qq363 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq5 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 qq29 _ _ qq5
       (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq358) :); have qq367 := (fun (qq360 : qq3 ≤ 0) => have qq365 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq3 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq3 qq362)
       (@HeckeWeil.Money.payZero 1 _) qq360) (@HeckeWeil.Money.payLe 1 _ _ _ qq5 qq25 (@HeckeWeil.Money.payLeft 1 qq29 _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) (HeckeWeil.Money.payRight _ _ _ qq29 _ qq361) qq359) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq364 qq365) :) :); (HeckeWeil.Money.refuteLe _ _ qq367 :)
     have qq374 := HeckeWeil.Money.payLeft _ _ _ qq73 _ (HeckeWeil.Money.payLeaf 1 1 (Param.g u))
     let qq375 := HeckeWeil.Money.scale 0 qq54
     let qq376 := qq375 + qq74
     have qq377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Param.g u)) _ (HeckeWeil.Money.payLeaf 40000000000 1 qq5)
     have qq378 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq376 _ qq374) (HeckeWeil.Money.payLeft _ _ _ qq376 _ qq377)
     let qq380 := HeckeWeil.Money.scale 2 (Param.g u) + qq29
     let qq381 := qq380 + qq376
     have qq382 := HeckeWeil.Money.payScale 1 40000000000 qq381 (HeckeWeil.Money.scale 2 (Param.g u) + HeckeWeil.Money.scale 40000000001 qq5 + qq376) qq5 (@HeckeWeil.Money.payLeft 40000000000 _ _ qq376 qq5
       (@HeckeWeil.Money.payRight 40000000000 qq29 _ _ qq5 (@HeckeWeil.Money.payLeaf 1 40000000000 qq5)))
     have qq383 := HeckeWeil.Money.payScale 1 1 qq381 (qq380 + (qq375 + HeckeWeil.Money.scale 3 qq71)) qq71 (@HeckeWeil.Money.payRight 1 qq376 _ qq380 qq71 (@HeckeWeil.Money.payRight 1 qq74 _ qq375 qq71 (@HeckeWeil.Money.payLeaf 2 1 qq71)))
     let qq386 := qq375 + HeckeWeil.Money.scale 4 qq71
     have qq387 := HeckeWeil.Money.payZero 39999999999 (HeckeWeil.Money.scale 1 (Param.g u) + qq29 + qq386)
     have qq388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Param.g u)) _ (HeckeWeil.Money.payLeaf 1 39999999999 qq5)
     let qq390 := HeckeWeil.Money.scale 1 (Param.g u) + qq73
     have qq391 := HeckeWeil.Money.payScale 1 2 (qq390 + qq376) (qq390 + qq386) qq71 (@HeckeWeil.Money.payRight 2 qq376 qq386 _ qq71 (@HeckeWeil.Money.payRight 2 qq74 _ qq375 qq71 (@HeckeWeil.Money.payLeaf 2 2 qq71)))
     have qq396 := fun (qq369 : qq54 = qq54) (qq370 : qq72 = qq73) (qq371 : Param.g u = qq71) (qq372 : 0 < qq5) => have qq379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ qq54
       (@HeckeWeil.Money.payLeft 1 _ _ qq74 qq54 (@HeckeWeil.Money.payLeaf 0 1 qq54))) qq378 (HeckeWeil.Money.weakenEq _ _ qq369) :); have qq384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq382 qq383 (HeckeWeil.Money.flipEq _ _ qq370) :);
       have qq385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ qq380 _ _ (@HeckeWeil.Money.payLeft 1 _ _ qq29 _ (HeckeWeil.Money.payLeaf 1 1 (Param.g u)))) (@HeckeWeil.Money.payRight 1 _ _ _ qq71
       (@HeckeWeil.Money.payRight 1 _ _ qq375 qq71 (@HeckeWeil.Money.payLeaf 3 1 qq71))) (HeckeWeil.Money.weakenEq _ _ qq371) :); have qq389 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq387 (HeckeWeil.Money.payLeft _ _ _ qq386 _ qq388) qq372 :);
       have qq395 := (fun (qq373 : qq74 ≤ qq54) => have qq392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq391 (@HeckeWeil.Money.payRight 1 qq376 _ qq390 qq54 (@HeckeWeil.Money.payLeft 1 qq375 _ qq74 qq54
       (@HeckeWeil.Money.payLeaf 0 1 qq54))) qq373 :); have qq393 := (HeckeWeil.Money.stepLT _ _ _ qq385 (HeckeWeil.Money.stepTL _ _ _ qq389 qq392) :); have qq394 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq379 qq384) qq393 :); (HeckeWeil.Money.crash _ qq394 :) :); (HeckeWeil.Money.refuteLe _ _ qq395 :)
     have qq410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 124730276 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 220157400 qq5)
     have qq411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 31182569 1) _ qq410
     let qq412 := HeckeWeil.Money.scale 2201574 qq78
     let qq413 := HeckeWeil.Money.scale 2201574 (Real.log 1) + (HeckeWeil.Money.scale 2201574 qq76 + qq412)
     let qq414 := HeckeWeil.Money.scale 2201574 qq77
     let qq415 := HeckeWeil.Money.scale 2201574 qq79
     let qq416 := HeckeWeil.Money.scale 2201574 qq80
     let qq417 := qq415 + qq416
     let qq418 := qq414 + qq417
     let qq419 := HeckeWeil.Money.scale 2201574 qq82
     let qq420 := qq419 + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq421 := qq418 + qq420
     have qq422 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (HeckeWeil.Money.payLeft _ _ _ qq413 _ qq411)
     let qq423 := HeckeWeil.Money.scale 31182569 1 + (qq127 + HeckeWeil.Money.scale 124730276 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq424 := HeckeWeil.Money.scale 220157400 qq5
     let qq425 := qq424 + HeckeWeil.Money.scale 124730276 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq426 := HeckeWeil.Money.payScale 2201574 100 (qq423 + qq413 + qq421) (HeckeWeil.Money.scale 31182569 1 + qq425 + qq413 + qq421) qq5 qq422
     have qq427 := HeckeWeil.Money.payLeft _ _ _ qq412 _ (HeckeWeil.Money.payLeaf 2201574 2201574 qq76)
     have qq428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2201574 (Real.log 1)) _ qq427
     have qq429 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (HeckeWeil.Money.payRight _ _ _ qq423 _ qq428)
     let qq431 := HeckeWeil.Money.scale 4403148 qq76
     let qq432 := HeckeWeil.Money.scale 2201574 (Real.log 1) + (qq431 + qq412)
     have qq433 := HeckeWeil.Money.payRight _ _ _ (qq423 + qq432) _ (@HeckeWeil.Money.payLeft 2201574 _ qq418 qq420 qq77 (@HeckeWeil.Money.payLeft 2201574 qq141 qq414 qq417 qq77 (@HeckeWeil.Money.payLeaf 0 2201574 qq77)))
     have qq434 := HeckeWeil.Money.payRight _ _ _ qq431 _ (HeckeWeil.Money.payLeaf 0 2201574 qq78)
     let qq435 := qq431 + HeckeWeil.Money.scale 0 qq78
     have qq436 := HeckeWeil.Money.payRight 2201574 qq435 (qq431 + qq412) (HeckeWeil.Money.scale 2201574 (Real.log 1)) qq78 qq434
     let qq437 := qq141 + qq417
     let qq438 := qq437 + qq420
     have qq439 := HeckeWeil.Money.payLeft _ _ _ qq438 _ (HeckeWeil.Money.payRight _ _ _ qq423 _ qq436)
     have qq441 := HeckeWeil.Money.payLeft _ _ _ qq435 _ (HeckeWeil.Money.payLeaf 0 2201574 (Real.log 1))
     let qq442 := HeckeWeil.Money.scale 0 (Real.log 1) + qq435
     have qq443 := HeckeWeil.Money.payRight 2201574 qq442 (HeckeWeil.Money.scale 2201574 (Real.log 1) + qq435) qq423 (Real.log 1) qq441
     have qq446 := HeckeWeil.Money.payLeaf 0 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq447 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq419 _ qq446)
     let qq448 := qq423 + qq442
     have qq449 := HeckeWeil.Money.payRight _ _ _ qq448 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq447)
     have qq450 := HeckeWeil.Money.payLeaf 2201574 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have qq451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq450
     let qq452 := qq419 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq453 := HeckeWeil.Money.payRight _ _ _ qq437 _ (HeckeWeil.Money.payRight _ _ _ qq452 _ qq451)
     let qq454 := qq452 + (HeckeWeil.Money.scale 4403148 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq455 := qq437 + qq454
     let qq456 := qq448 + qq455
     have qq457 := HeckeWeil.Money.payScale 2201574 1 (qq448 + (qq437 + (qq452 + (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4095 0)))))) qq456 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) (HeckeWeil.Money.payRight _ _ _ qq448 _ qq453)
     have qq458 := HeckeWeil.Money.payLeaf 2201574 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))
     have qq459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4403148 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq458
     have qq460 := HeckeWeil.Money.payRight _ _ _ qq437 _ (HeckeWeil.Money.payRight _ _ _ qq452 _ qq459)
     have qq461 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq457 (HeckeWeil.Money.payRight _ _ _ qq448 _ qq460)
     have qq463 := HeckeWeil.Money.payLeaf 124730276 26418888 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 31182569 1) _ (HeckeWeil.Money.payRight _ _ _ qq127 _ qq463)
     have qq465 := HeckeWeil.Money.payLeft _ _ _ qq455 _ (HeckeWeil.Money.payLeft _ _ _ qq442 _ qq464)
     let qq466 := qq127 + HeckeWeil.Money.scale 151149164 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq467 := HeckeWeil.Money.scale 31182569 1 + qq466
     have qq468 := HeckeWeil.Money.payScale 2201574 12 qq456 (qq467 + qq442 + qq455) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq465
     have qq469 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq468 (@HeckeWeil.Money.payLeft 2201574 _ _ qq455 _ (@HeckeWeil.Money.payRight 2201574 qq442 _ qq467 _ qq441))
     have qq471 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeaf 0 2201574 qq79)
     have qq472 := HeckeWeil.Money.payRight 2201574 (qq205 + qq416) qq417 qq141 qq79 qq471
     let qq473 := qq467 + (HeckeWeil.Money.scale 2201574 (Real.log 1) + qq435)
     have qq474 := HeckeWeil.Money.payRight _ _ _ qq473 _ (HeckeWeil.Money.payLeft _ _ _ qq454 _ qq472)
     have qq475 := HeckeWeil.Money.payLeft _ _ _ (qq205 + qq416) _ (HeckeWeil.Money.payLeaf 0 2201574 qq77)
     have qq476 := HeckeWeil.Money.payRight _ _ _ qq473 _ (HeckeWeil.Money.payLeft _ _ _ qq454 _ qq475)
     have qq477 := HeckeWeil.Money.payLeft _ _ _ qq454 _ (@HeckeWeil.Money.payRight 2201574 _ _ qq414 qq80 (@HeckeWeil.Money.payRight 2201574 qq416 _ qq205 qq80 (@HeckeWeil.Money.payLeaf 2201574 2201574 qq80)))
     have qq478 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq476 (HeckeWeil.Money.payRight _ _ _ qq473 _ qq477)
     have qq481 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2201574 qq82)
     have qq482 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4403148 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq481
     let qq483 := HeckeWeil.Money.scale 4403148 qq80
     let qq484 := qq414 + (qq205 + qq483)
     have qq485 := HeckeWeil.Money.payRight _ _ _ qq473 _ (HeckeWeil.Money.payRight _ _ _ qq484 _ qq482)
     have qq486 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4403148 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq219 _ qq446)
     have qq487 := HeckeWeil.Money.payRight _ _ _ qq473 _ (HeckeWeil.Money.payRight _ _ _ qq484 _ qq486)
     have qq488 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq487 (@HeckeWeil.Money.payLeft 2201574 qq473 _ _ qq78 (@HeckeWeil.Money.payRight 2201574 _ qq432 qq467 qq78 qq436))
     let qq490 := qq219 + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     let qq491 := qq484 + (qq490 + (HeckeWeil.Money.scale 4403148 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))))
     have qq492 := HeckeWeil.Money.payLeft _ _ _ qq491 _ (@HeckeWeil.Money.payLeft 31182569 _ qq467 qq432 _ (@HeckeWeil.Money.payLeft 31182569 _ _ qq466 _ (@HeckeWeil.Money.payLeaf 0 31182569 _)))
     let qq493 := HeckeWeil.Money.scale 0 1 + qq466 + qq432 + qq491
     have qq494 := HeckeWeil.Money.payScale 4499 6931 qq493 (qq467 + qq432 + qq491) 1 qq492
     have qq495 := HeckeWeil.Money.payLeaf 151149164 44990000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq127 _ qq495)
     have qq497 := HeckeWeil.Money.payLeft _ _ _ qq491 _ (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq496)
     let qq498 := HeckeWeil.Money.scale 0 1 + (qq127 + HeckeWeil.Money.scale 196139164 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq432
     let qq499 := qq498 + qq491
     have qq500 := HeckeWeil.Money.payScale 4499 10000 qq493 qq499 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq497
     let qq502 := qq490 + (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)))
     let qq503 := qq484 + qq502
     let qq504 := qq498 + qq503
     have qq505 := HeckeWeil.Money.payScale 1266 1739 qq504 qq499 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) (@HeckeWeil.Money.payRight 2201574 _ qq491 qq498 _ (@HeckeWeil.Money.payRight 2201574 _ _ qq484 _
       (@HeckeWeil.Money.payRight 2201574 _ _ qq490 _ qq451)))
     have qq506 := HeckeWeil.Money.payLeaf 196139164 51119814 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq127 _ qq506)
     have qq508 := HeckeWeil.Money.payLeft _ _ _ qq503 _ (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq507)
     let qq509 := HeckeWeil.Money.scale 0 1 + (qq127 + HeckeWeil.Money.scale 247258978 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq510 := HeckeWeil.Money.payScale 1266 40379 qq504 (qq509 + qq432 + qq503) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq508
     have qq513 := HeckeWeil.Money.payRight _ _ _ (qq509 + qq413) _ (@HeckeWeil.Money.payLeft 2201574 qq484 _ qq502 qq79 (@HeckeWeil.Money.payRight 2201574 _ _ qq414 qq79 (@HeckeWeil.Money.payLeft 2201574 qq205 qq415 qq483 qq79
       (HeckeWeil.Money.payLeaf 0 2201574 qq79))))
     have qq515 := HeckeWeil.Money.payLeft _ _ _ (qq414 + (qq415 + qq483) + qq502) _ (@HeckeWeil.Money.payLeft 220157400 qq509 _ qq413 qq5 (@HeckeWeil.Money.payRight 220157400 _ _ _ qq5 (@HeckeWeil.Money.payLeft 220157400 qq127 qq424 _ qq5
       (HeckeWeil.Money.payLeaf 0 220157400 qq5))))
     have qq517 := HeckeWeil.Money.payLeft _ _ _ qq502 _ (@HeckeWeil.Money.payRight 2201574 qq417 _ qq414 qq80 (@HeckeWeil.Money.payRight 2201574 qq416 qq483 qq415 qq80 (@HeckeWeil.Money.payLeaf 2201574 2201574 qq80)))
     let qq518 := HeckeWeil.Money.scale 0 1 + (qq424 + HeckeWeil.Money.scale 247258978 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq413
     have qq519 := HeckeWeil.Money.payLeaf 247258978 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq424 _ qq519)
     let qq521 := qq418 + qq502
     have qq522 := HeckeWeil.Money.payLeft _ _ _ qq521 _ (HeckeWeil.Money.payLeft _ _ _ qq413 _ qq520)
     let qq523 := HeckeWeil.Money.scale 0 1 + (qq424 + HeckeWeil.Money.scale 249460552 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq413
     have qq524 := HeckeWeil.Money.payScale 2201574 1 (qq518 + qq521) (qq523 + qq521) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq522
     have qq525 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0))) _ (HeckeWeil.Money.payLeaf 0 2201574 qq82)
     have qq526 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 2201574 (Real.log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq525
     have qq527 := HeckeWeil.Money.payRight _ _ _ qq523 _ (HeckeWeil.Money.payRight _ _ _ qq418 _ qq526)
     have qq529 := HeckeWeil.Money.payLeaf 124730276 124730276 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ qq424 _ qq529)
     have qq531 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (HeckeWeil.Money.payLeft _ _ _ qq413 _ qq530)
     have qq532 := HeckeWeil.Money.payScale 31182569 4 (HeckeWeil.Money.scale 0 1 + qq425 + qq413 + qq421) (qq523 + qq421) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq531
     have qq533 := HeckeWeil.Money.payLeft _ _ _ qq425 _ (HeckeWeil.Money.payLeaf 0 31182569 1)
     have qq534 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (HeckeWeil.Money.payLeft _ _ _ qq413 _ qq533)
     have qq539 := fun (qq397 : qq76 = HeckeWeil.Money.scale 100 qq5) (qq398 : qq77 = -qq78) (qq399 : Real.log 1 = 0) (qq400 : Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4095 0)) (qq401 : Real.log (HeckeWeil.Money.NormLemma.qp 4095 0) = HeckeWeil.Money.scale 12 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq402 : qq79 = qq81) (qq403 : qq82 = Real.log (HeckeWeil.Money.NormLemma.qp 39999999999 0) + qq78) (qq404 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq405 : HeckeWeil.Money.scale 1739 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) ≤ HeckeWeil.Money.scale 40379 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq406 : qq76 < qq79)
       (qq407 : 0 < qq5) (qq408 : qq80 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq82) => have qq430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq426 qq429 (HeckeWeil.Money.flipEq _ _ qq397) :);
       have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq433 (HeckeWeil.Money.payNeg _ _ _ _ qq439) (HeckeWeil.Money.weakenEq _ _ qq398) :); have qq444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq438 _ qq443)
       (@HeckeWeil.Money.payZero 2201574 _) (HeckeWeil.Money.weakenEq _ _ qq399) :); have qq445 := (HeckeWeil.Money.stepLL _ _ _ qq430 (HeckeWeil.Money.stepLL _ _ _ qq440 qq444) :);
       have qq462 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq449 qq461 (@HeckeWeil.Money.weakenEq _ _ qq400) :); have qq470 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq448 _ qq460) qq469
       (@HeckeWeil.Money.weakenEq _ _ qq401) :); have qq479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq474 qq478 (HeckeWeil.Money.weakenEq _ _ qq402) :); have qq480 := (HeckeWeil.Money.stepLL _ _ _ qq462
       (HeckeWeil.Money.stepLL _ _ _ qq470 qq479) :); have qq489 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq485 qq488 (@HeckeWeil.Money.weakenEq qq82 _ qq403) :); have qq501 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq494 qq500 qq404 :);
       have qq511 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq505 qq510 qq405 :); have qq512 := (HeckeWeil.Money.stepLT _ _ _ qq489 (HeckeWeil.Money.stepTL _ _ _ qq501 qq511) :); have qq514 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 2201574 _ _ qq503 qq76 (@HeckeWeil.Money.payRight 2201574 qq413 qq432 qq509 qq76 qq428)) qq513 qq406 :); have qq516 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 220157400 _) qq515 qq407 :); have qq528 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq518 _ qq517) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq524 qq527) qq408 :); have qq538 := (fun
       (qq409 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq535 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq532 qq534 qq409 :); have qq536 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepTT _ _ _ qq514 qq516) (HeckeWeil.Money.stepTT _ _ _ qq528 qq535) :); have qq537 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq445 qq480) (HeckeWeil.Money.stepTT _ _ _ qq512 qq536) :);
       (HeckeWeil.Money.crash _ qq537 :) :); (HeckeWeil.Money.refuteLt _ _ qq538 :)
     have qq540 := HeckeWeil.Money.stepTL _ _ _ qq38 (HeckeWeil.Money.flipEq _ _ qq43)
     have qq542 := HeckeWeil.Money.DB.logPosLe _ _ qq540 (HeckeWeil.Money.weakenEq _ _ qq43)
     have qq543 := HeckeWeil.Money.LogConst.powBound 9765624 1 1739 40379 rfl
     have qq544 := HeckeWeil.Money.LogConst.splitLog 4095 1 12 0 rfl
     have qq545 := HeckeWeil.Money.LogConst.splitLog 39999999999 9765624 1 4095 rfl
     have qq546 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
     have qq547 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
     have qq548 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq546 qq547) (HeckeWeil.Money.NormLemma.rr qq5)
     have qq549 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
     have qq550 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast Param.B * Param.h u) _ _ (HeckeWeil.Money.NormLemma.rr (Param.g u)) qq548
     have qq551 := HeckeWeil.Money.Translate.yes _ _ qq550 (Param.g_eq u)
     have qq552 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq556 := fun (qq1 : ¬(Param.g u + Param.h u) / Param.h u ≤ Param.P u) => have qq67 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq66 qq1) :); have qq68 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.DB.evenNN qq4 50) qq67 :); have qq541 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq540) qq67 :); have qq553 := (HeckeWeil.Money.protectCut _ qq356 (HeckeWeil.Money.protectCut _ qq368)
       (HeckeWeil.Money.protectCut _ qq396) (HeckeWeil.Money.protectCut _ qq539) qq45 qq541 qq542 (HeckeWeil.Money.DB.rpLog _ _ _ qq36 qq37) (HeckeWeil.Money.DB.mulLogP _ _ qq68) (@HeckeWeil.Money.DB.logPosLe _ qq2
       (@Real.exp_pos _) qq22) qq68 qq543 qq544 qq545 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq551 (@Real.log_exp _) qq552 (HeckeWeil.Money.DB.mulScale 39999999999 0 qq5)
       (HeckeWeil.Money.NormLemma.rr qq54) (Real.log_inv qq5) (HeckeWeil.Money.DB.powLog qq4 100) HeckeWeil.Money.DB.onePos :); have qq554 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq60 qq68 qq553) :);
       (HeckeWeil.Money.badPair _ _ qq46 (HeckeWeil.Money.protectCut _ qq52 qq554) :)
     exact Classical.byContradiction qq556)

lemma displ_add_left [ScoreTheory X] (x y : X) :
    displ x (cadd x y) = displ 0 y := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, law⟩ := h.scores
  have e := law.map_diff hx (h.flat.cadd_mem hx hy)
  have f := law.map_eval hy
  rw [ENNReal.ofReal_one, one_smul] at e f
  rw [← e, ← f]
  refine MeasureTheory.Measure.map_congr ((law.ae_cadd hx hy).mono fun ω hw => ?_)
  dsimp only
  rw [hw, add_sub_cancel_left]

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, displ_add_left, bit_law _ _ hn, gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.ShaFiniteness.Edge
