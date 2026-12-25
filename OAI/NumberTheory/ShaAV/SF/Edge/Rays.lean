-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Edge.Packet
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
import OAI.NumberTheory.ShaFiniteness.Edge.Rays

/- Modified from ShaFiniteness.Edge.Rays; see also credits in ShaFiniteness. -/

/-!
# Cell readings for the edge star
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : ParamV) := Fin u.d → ℤ
abbrev Key (u : ParamV) := Fin u.d → u.Γ

variable {u : ParamV} {X : Type*} [Flags X]
  (m : Meter X) (p : PacketV u) (q : Key u) (e : Dir u)

/-- Tag paired with the digit. -/
def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)

/-- Code compressing directions to the small alphabet at each cell. -/
def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [PacketV.tag, tagV, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [PacketV.tag, tagV, p.m.dep h]

def root := m.f u.base (joint p q 0)

def point := m.f u.base (p.tag q e)

def bit := m.f u.base p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u.base (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u.base (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u.base p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u.base (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u.base) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

/-- The root can equivalently be formed from any direction.
No translation or wrap error needed -- the pair of readings gives exactly the
same partition of tape outcomes. -/
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u.base (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u.base (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u.base p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u.base p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u.base (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by (set_option backward.isDefEq.respectTransparency false in
                                 have qq2 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.steps u))
                                 have qq3 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq2
                                 have qq4 := HeckeWeil.Money.Translate.yes _ _ qq3 (And.left (ParamV.steps_bounds u))
                                 have qq5 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq4
                                 let qq7 := Real.log (Nat.cast (Param.r u.base))
                                 let qq8 := qq7⁻¹
                                 have qq12 := fun (qq6 : qq8 < 0) => have qq11 := (fun (qq9 : 0 ≤ qq7) => have qq10 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq7) qq9 :); (HeckeWeil.Money.absurdLe _ _ qq10 qq6 :) :);
                                   (HeckeWeil.Money.refuteLe _ _ qq11 :)
                                 let qq16 := qq8 * ParamV.g u
                                 have qq23 := fun (qq18 : qq16 < 0) (qq19 : 0 ≤ qq8) => have qq22 := (fun (qq20 : 0 ≤ ParamV.g u) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq19 qq20) qq18 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq22 :)
                                 have qq28 := fun (qq24 : 0 ≤ qq8) => have qq27 := (fun (qq25 : qq7 < 0) => have qq26 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq7) qq25 :); (HeckeWeil.Money.absurdLt _ _ qq26 qq24 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ qq27 :)
                                 have qq32 := fun (qq13 : Nat.cast (ParamV.steps u) * qq7 ≤ ParamV.g u) (qq14 : @LE.le ℝ _ 0 (Nat.cast (ParamV.steps u))) (qq15 : qq16 < 0) => have qq31 := (fun (qq17 : 0 ≤ qq8) =>
                                   have qq29 := (HeckeWeil.Money.DB.mulNN _ _ qq14 (HeckeWeil.Money.protectCut _ qq28 qq17) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq23 qq15 qq17)
                                   (HeckeWeil.Money.stepLL _ _ _ qq29 qq13) :) :); (HeckeWeil.Money.refuteLe _ _ qq31 :)
                                 have qq33 := HeckeWeil.Money.Translate.rdiv (ParamV.g u) (ParamV.h u)
                                 have qq34 := HeckeWeil.Money.NormLemma.ticomm (ParamV.g u) qq8
                                 have qq35 := HeckeWeil.Money.NormLemma.tr _ (ParamV.g u * qq8) _ qq33 qq34
                                 have qq36 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq35
                                 have qq45 := fun (qq40 : qq16 ≤ 0) (qq41 : qq8 < 0) => have qq44 := (fun (qq42 : ParamV.g u < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMM _ _ qq41 qq42) qq40 :);
                                   (HeckeWeil.Money.refuteLt _ _ qq44 :)
                                 have qq47 := HeckeWeil.Money.weakenEq _ (Nat.cast (ParamV.steps u) * qq7) (ParamV.g_eq u)
                                 have qq49 := fun (qq1 : ¬0 ≤ ParamV.g u / ParamV.h u) => have qq37 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq36 qq1) :); have qq38 := (HeckeWeil.Money.protectCut _ qq32
                                   (@HeckeWeil.Money.flipEq _ _ (@ParamV.g_eq u)) (HeckeWeil.Money.Translate.nn _ _ qq2) qq37 :); have qq39 := (HeckeWeil.Money.DB.mulPM _ _ qq5 (HeckeWeil.Money.protectCut _ qq12 qq38) :);
                                   have qq46 := (HeckeWeil.Money.protectCut _ qq45 (HeckeWeil.Money.relax _ _ qq37) qq38 :); (HeckeWeil.Money.badPair _ _ qq39 (HeckeWeil.Money.stepLL _ _ _ qq46 qq47) :)
                                 exact Classical.byContradiction qq49))]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast (Param.r u.base)
     let qq3 := Real.log qq2
     have qq4 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq10 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq14 := fun (qq5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq6 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq5 :); have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq6 :); have qq13 := (fun (qq7 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq10 qq7 :); have qq12 := (HeckeWeil.Money.stepTT _ _ _ qq8 (HeckeWeil.Money.stepTT _ _ _ qq9 qq11) :);
       (HeckeWeil.Money.crash _ qq12 :) :); (HeckeWeil.Money.refuteLt _ _ qq13 :)
     have qq15 := HeckeWeil.Money.protectCut _ qq14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq16 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq4 2) HeckeWeil.Money.DB.onePos qq15
     have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq18
     have qq20 := HeckeWeil.Money.NormLemma.tr _ _ _ qq19 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq20
     let qq22 : ℝ := Nat.cast u.base.t
     have qq23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq21) (HeckeWeil.Money.NormLemma.rr qq22)
     have qq24 := HeckeWeil.Money.Translate.yes _ _ qq23 (Param.t_big u.base)
     have qq25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq24
     let qq27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq22)
     let qq28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq22
     have qq31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq27) _ (HeckeWeil.Money.payLeaf 0 1 qq28)
     have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq31
     have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq28) _ (HeckeWeil.Money.payLeaf 1 1 qq27)
     have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq33
     have qq39 := fun (qq26 : qq27 = qq28) (qq29 : qq27 ≤ qq3) => have qq35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq32 qq34 (HeckeWeil.Money.flipEq _ _ qq26) :); have qq38 := (fun (qq30 : qq3 < qq28) =>
       have qq36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq27 qq3 qq34 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq29) (@HeckeWeil.Money.payLt 0 _ _ _ qq3 qq28
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq32 qq30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq35 qq36) :) :); (HeckeWeil.Money.refuteLt _ _ qq38 :)
     have qq40 := HeckeWeil.Money.NormLemma.ticomm qq22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq42 := HeckeWeil.Money.DB.rpPos _ qq22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq22 qq22
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq22)))
     have qq44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq43
     have qq45 := HeckeWeil.Money.Translate.yes _ _ qq44 (Param.r_eq u.base)
     have qq46 := HeckeWeil.Money.DB.logPosLe _ _ qq42 (HeckeWeil.Money.flipEq _ _ qq45)
     have qq47 := HeckeWeil.Money.protectCut _ qq39 (HeckeWeil.Money.DB.rpLog _ _ _ qq40 qq41) qq46
     have qq48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq3) (HeckeWeil.Money.DB.mulPP _ _ qq16 qq25) qq47
     let qq50 := qq3⁻¹
     have qq54 := fun (qq49 : qq50 ≤ 0) => have qq53 := (fun (qq51 : 0 < qq3) => have qq52 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq3) qq51 :); (HeckeWeil.Money.absurdLt _ _ qq52 qq49 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq53 :)
     let qq56 := qq50 * ParamV.g u
     have qq61 := fun (qq55 : 0 < qq56) (qq57 : ParamV.g u ≤ 0) => have qq60 := (fun (qq58 : 0 ≤ qq50) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq58 qq57) qq55 :); (HeckeWeil.Money.refuteLe _ _ qq60 :)
     have qq62 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq2 qq2 _ _ (HeckeWeil.Money.NormLemma.rr qq2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq2 99))
     have qq63 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq62 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have qq64 := HeckeWeil.Money.Translate.yes _ _ qq63 (@And.left _ _ (@ParamV.P_bounds u))
     have qq65 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq2 50) qq64
     have qq66 := HeckeWeil.Money.Translate.rdiv (ParamV.g u) (ParamV.h u)
     have qq67 := HeckeWeil.Money.NormLemma.ticomm (ParamV.g u) qq50
     have qq68 := HeckeWeil.Money.NormLemma.tr _ (ParamV.g u * qq50) _ qq66 qq67
     have qq69 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq68 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     let qq75 := Real.log qq56
     let qq77 := Real.log (qq2 ^ 100)
     let qq80 := Real.log qq50
     let qq83 := Real.log (Nat.cast u.Y)
     let qq84 := Real.log (qq22 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
     let qq86 : ℝ := Nat.cast (ParamV.steps u)
     let qq87 := Real.log qq86
     let qq89 := Real.log qq22
     let qq91 := qq86 * qq3
     let qq101 := Real.log qq3
     let qq103 := HeckeWeil.Money.scale 170141183460469231731687303715884105728005 qq101
     let qq104 := HeckeWeil.Money.scale 5 qq75
     have qq105 := HeckeWeil.Money.payLeft _ _ _ qq104 _ (HeckeWeil.Money.payLeaf 0 5 qq80)
     have qq106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq103 _ qq105)
     let qq107 := HeckeWeil.Money.scale 5 (Real.log (ParamV.P u)) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq108 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 1 + HeckeWeil.Money.scale 500 qq3 + qq107
     let qq109 := Real.log qq91
     let qq110 := HeckeWeil.Money.scale 5 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 5 qq109
     let qq111 := HeckeWeil.Money.scale 5 qq87
     let qq112 := Real.log qq28
     let qq113 := HeckeWeil.Money.scale 170141183460469231731687303715884105728000 qq112
     let qq114 := HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq113
     let qq115 := qq110 + (qq111 + qq114)
     let qq116 := HeckeWeil.Money.scale 170141183460469231731687303715884105728000 qq89
     let qq117 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000 qq83
     let qq118 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000 qq84 + qq117
     let qq119 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq118
     let qq120 := qq116 + HeckeWeil.Money.scale 5 qq77 + qq119
     let qq121 := qq115 + qq120
     have qq122 := HeckeWeil.Money.payLeft _ _ _ qq121 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq106)
     have qq123 := HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 5 qq101
     have qq124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq80 + qq104) _ qq123
     have qq125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1)) _ qq124
     have qq126 := HeckeWeil.Money.payLeft _ _ _ qq121 _ (HeckeWeil.Money.payRight _ _ _ qq108 _ qq125)
     let qq128 := HeckeWeil.Money.scale 170141183460469231731687303715884105728000 qq101
     let qq129 := qq128 + (HeckeWeil.Money.scale 0 qq80 + qq104)
     let qq130 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1) + qq129
     have qq131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 1) _
       (HeckeWeil.Money.payLeaf 0 500 qq3)
     have qq132 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq131)
     let qq133 := HeckeWeil.Money.scale 0 qq3
     let qq134 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 1 + qq133 + qq107
     let qq135 := qq134 + qq130
     have qq136 := HeckeWeil.Money.payScale 5 100 (qq135 + qq121) (qq108 + qq130 + qq121) qq3 (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq132)
     have qq137 := HeckeWeil.Money.payRight _ _ _ qq115 _ (@HeckeWeil.Money.payLeft 5 _ _ qq119 qq77 (@HeckeWeil.Money.payRight 5 _ _ qq116 qq77 (@HeckeWeil.Money.payLeaf 5 5 qq77)))
     have qq139 := HeckeWeil.Money.payLeaf 1179248542564512245132324702054792736800767999999653449999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 170141183460469231731687303715884105727999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq140 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq139)
     let qq141 := HeckeWeil.Money.scale 10 qq77
     let qq142 := qq116 + qq141
     let qq143 := qq115 + (qq142 + qq119)
     have qq144 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq140)
     let qq145 := HeckeWeil.Money.scale 1179248542564512245132324702054792736800767999999653449999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 1 + qq133
     let qq146 := qq145 + qq107
     let qq147 := qq146 + qq130
     let qq148 := qq147 + qq143
     have qq149 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999995 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq148 (qq135 + qq143) 1 qq144
     have qq150 := HeckeWeil.Money.payLeft _ _ _ qq130 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999995 qq107 _ qq145 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999995 _ _ _ _
       (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999995 17014118346046923173168730371588410572799999999995 _)))
     have qq151 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999995 1 qq148 (qq145 + (HeckeWeil.Money.scale 5 (Real.log (ParamV.P u)) + HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq130 + qq143)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq150)
     have qq153 := HeckeWeil.Money.payRight _ _ _ qq115 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999995 qq119 _ qq142 _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999995 _ _ qq118 _
       (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999995 17014118346046923173168730371588410572799999999995 _)))
     have qq155 := HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 170141183460469231731687303715884105728000 (Real.log 1)
     have qq156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq155
     have qq157 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payLeft _ _ _ qq129 _ qq156)
     let qq158 := qq115 + (qq142 + (HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq118))
     have qq162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000000000 _ _ qq117 qq84
       (@HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572800000000000 qq84))
     have qq163 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq162)
     let qq164 := qq146 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq129)
     let qq165 := HeckeWeil.Money.scale 0 qq84
     let qq166 := HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (qq165 + qq117)
     let qq167 := qq142 + qq166
     let qq168 := qq164 + (qq115 + qq167)
     have qq169 := HeckeWeil.Money.payScale 170141183460469231731687303715884105728000 100000000 qq168 (qq164 + qq158) qq84 (HeckeWeil.Money.payRight _ _ _ qq164 _ qq163)
     have qq170 := HeckeWeil.Money.payRight _ _ _ qq115 _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq142 _ qq166 qq89 (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq116 _ qq141 qq89
       (@HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 170141183460469231731687303715884105728000 qq89)))
     let qq171 := HeckeWeil.Money.scale 340282366920938463463374607431768211456000 qq89 + qq141 + qq166
     let qq172 := qq115 + qq171
     have qq173 := HeckeWeil.Money.payScale 170141183460469231731687303715884105728000 1 qq168 (qq164 + qq172) qq89 (HeckeWeil.Money.payRight _ _ _ qq164 _ qq170)
     have qq175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq80) _ (HeckeWeil.Money.payLeaf 0 5 qq75)
     have qq176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq175)
     have qq177 := HeckeWeil.Money.payLeft _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq146 _ qq176)
     have qq178 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq75) _ (HeckeWeil.Money.payLeaf 0 5 qq80)
     have qq179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq178)
     have qq180 := HeckeWeil.Money.payLeft _ _ _ qq172 _ (HeckeWeil.Money.payRight _ _ _ qq146 _ qq179)
     have qq181 := HeckeWeil.Money.payLeaf 5 5 (Real.log (ParamV.g u))
     have qq182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5 qq109) _ qq181
     have qq183 := HeckeWeil.Money.payLeft _ _ _ (qq111 + qq114) _ qq182
     let qq184 := HeckeWeil.Money.scale 5 qq80
     let qq185 := qq184 + HeckeWeil.Money.scale 0 qq75
     let qq186 := qq146 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + (qq128 + qq185))
     have qq187 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq183)
     have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10 (Real.log (ParamV.g u))) _ (HeckeWeil.Money.payLeaf 0 5 qq109)
     have qq190 := HeckeWeil.Money.payLeft _ _ _ (qq111 + qq114) _ qq189
     have qq191 := HeckeWeil.Money.payRight _ _ _ qq186 _ (HeckeWeil.Money.payLeft _ _ _ qq171 _ qq190)
     have qq192 := HeckeWeil.Money.payLeft _ _ _ qq114 _ (HeckeWeil.Money.payLeaf 5 5 qq87)
     let qq193 := HeckeWeil.Money.scale 10 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 qq109
     have qq194 := HeckeWeil.Money.payLeft _ _ _ qq171 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq192)
     let qq195 := qq193 + (HeckeWeil.Money.scale 10 qq87 + qq114)
     have qq196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq123)
     have qq197 := HeckeWeil.Money.payLeft _ _ _ (qq195 + qq171) _ (HeckeWeil.Money.payRight _ _ _ qq146 _ qq196)
     have qq198 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq186 _ qq194) qq197
     have qq200 := HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105728000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10 qq87) _ (HeckeWeil.Money.payLeft _ _ _ qq113 _ qq200)
     have qq202 := HeckeWeil.Money.payLeft _ _ _ qq167 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq201)
     let qq203 := qq103 + qq185
     let qq204 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq203
     let qq205 := qq146 + qq204
     have qq206 := HeckeWeil.Money.payRight _ _ _ qq195 _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq142 _ qq166 qq89 (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq116 _ qq141 qq89
       (@HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 170141183460469231731687303715884105728000 qq89)))
     have qq207 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq205 _ qq202) (HeckeWeil.Money.payRight _ _ _ qq205 _ qq206)
     have qq208 := HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 170141183460469231731687303715884105728000 qq112
     have qq209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq208
     have qq210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10 qq87) _ qq209
     have qq211 := HeckeWeil.Money.payLeft _ _ _ qq167 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq210)
     have qq217 := fun (qq212 : 0 < qq91) (qq213 : 0 ≤ qq86) => have qq216 := (fun (qq214 : qq3 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq213 qq214) qq212 :); (HeckeWeil.Money.refuteLe _ _ qq216 :)
     have qq221 := HeckeWeil.Money.payLeft _ _ _ qq204 _
       (@HeckeWeil.Money.payLeft 1179248542564512245132324702054792736800767999999653449999999999999999999999999999999999999999999999999999894910086880820926762787751851685090467262758912 _ qq145 qq107 _
       (@HeckeWeil.Money.payLeft 1179248542564512245132324702054792736800767999999653449999999999999999999999999999999999999999999999999999894910086880820926762787751851685090467262758912 _ _ qq133 _
       (@HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 1179248542564512245132324702054792736800767999999653449999999999999999999999999999999999999999999999999999894910086880820926762787751851685090467262758912 _)))
     let qq222 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 qq112
     let qq223 := qq193 + (HeckeWeil.Money.scale 10 qq87 + qq222)
     let qq224 := qq223 + qq167
     let qq225 := HeckeWeil.Money.scale 170141183460469231731687303715884105728000 1 + qq133 + qq107
     let qq226 := qq225 + qq204 + qq224
     have qq227 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 6931 qq226 (qq205 + qq224) 1
       (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq221)
     have qq228 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ qq228
     have qq230 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq203 _ qq229)
     let qq231 := qq225 + (HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696776084248586339900104204190588505612615680000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq203) + qq224
     have qq232 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 10000 qq226 qq231 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq230)
     have qq236 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ qq236
     have qq238 := HeckeWeil.Money.payRight _ _ _ qq225 _ (HeckeWeil.Money.payLeft _ _ _ qq203 _ qq237)
     let qq239 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq203
     let qq240 := qq225 + qq239 + qq224
     have qq241 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999984839910130121810045011466177003578527318016 10000 qq240 qq231 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq238)
     have qq242 := HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 1
     have qq243 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq242)
     have qq244 := HeckeWeil.Money.payLeft _ _ _ qq224 _ (HeckeWeil.Money.payLeft _ _ _ qq239 _ qq243)
     let qq245 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910427163187847701251215226292522235474214912 1 + qq133 + qq107
     let qq246 := qq245 + qq239
     have qq247 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999984839910130121810045011466177003578527318016 6932 qq240 (qq246 + qq224) 1 qq244
     have qq249 := HeckeWeil.Money.payRight _ _ _ qq223 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999995 _ qq166 qq142 _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999995 _ _ _ _
       (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999995 17014118346046923173168730371588410572799999999995 _)))
     have qq250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999995 qq117 _ qq165 qq83 (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000 17014118346046923173168730371588410572799999999995 qq83))
     have qq251 := HeckeWeil.Money.payRight _ _ _ qq223 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq250)
     have qq253 := HeckeWeil.Money.payLeft _ _ _ (qq142 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (qq165 + HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999995 qq83))) _
       (@HeckeWeil.Money.payRight 5 _ _ qq193 qq87 (@HeckeWeil.Money.payLeft 5 qq111 _ qq222 qq87 (HeckeWeil.Money.payLeaf 5 5 qq87)))
     have qq254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (@HeckeWeil.Money.payRight 5 _ _ qq165 qq83
       (@HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999995 5 qq83))
     let qq255 := qq193 + (qq111 + qq222)
     have qq256 := HeckeWeil.Money.payRight _ _ _ qq255 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq254)
     have qq258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572800000000000 qq117 _ qq165 qq83 (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000 17014118346046923173168730371588410572800000000000 qq83))
     have qq259 := HeckeWeil.Money.payRight _ _ _ qq255 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq258)
     have qq260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000000000 qq165 _ qq117 qq84 (@HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572800000000000 qq84))
     have qq261 := HeckeWeil.Money.payRight _ _ _ qq255 _ (HeckeWeil.Money.payRight _ _ _ qq142 _ qq260)
     have qq263 := HeckeWeil.Money.payRight _ _ _ qq255 _ (@HeckeWeil.Money.payLeft 5 _ qq142 qq119 qq77 (@HeckeWeil.Money.payRight 5 _ qq141 qq116 qq77 (@HeckeWeil.Money.payLeaf 5 5 qq77)))
     have qq264 := HeckeWeil.Money.payLeaf 5 5 (Real.log (ParamV.P u))
     have qq265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999995
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq264
     have qq266 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910427163187847701251215226292522235474214912 1 + qq133) _ qq265
     let qq267 := qq255 + qq120
     have qq268 := HeckeWeil.Money.payLeft _ _ _ qq267 _ (HeckeWeil.Money.payLeft _ _ _ qq239 _ qq266)
     have qq272 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 5 qq185 _ qq103 qq75 (@HeckeWeil.Money.payRight 5 _ qq104 qq184 qq75
       (HeckeWeil.Money.payLeaf 0 5 qq75)))
     have qq273 := HeckeWeil.Money.payLeft _ _ _ qq267 _ (HeckeWeil.Money.payRight _ _ _ qq245 _ qq272)
     let qq275 := qq184 + qq104
     let qq276 := qq103 + qq275
     let qq277 := qq245 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq276)
     have qq278 := HeckeWeil.Money.payRight _ _ _ qq277 _ (@HeckeWeil.Money.payLeft 5 _ qq255 qq120 _ (@HeckeWeil.Money.payLeft 5 _ qq193 _ _ (@HeckeWeil.Money.payLeft 5 _ _ _ _ qq181)))
     have qq279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5 (Real.log (ParamV.g u))) _ (HeckeWeil.Money.payLeaf 0 5 qq109)
     have qq280 := HeckeWeil.Money.payLeft _ _ _ (qq111 + qq222) _ qq279
     have qq281 := HeckeWeil.Money.payRight _ _ _ qq277 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq280)
     have qq283 := HeckeWeil.Money.payRight _ _ _ qq277 _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 _ _ qq120 qq112 (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ _ qq110 qq112
       (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ qq222 qq111 qq112 qq209)))
     have qq284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq103 _ qq275 qq101
       (@HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728005 170141183460469231731687303715884105728000 qq101))
     let qq285 := qq110 + (qq111 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq113)) + qq120
     have qq286 := HeckeWeil.Money.payLeft _ _ _ qq285 _ (HeckeWeil.Money.payRight _ _ _ qq245 _ qq284)
     have qq288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848398761018851179511651198395428353504968704000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 qq103 _ qq275 qq101
       (@HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728005 170141183460469231731687303715884105728000 qq101))
     have qq289 := HeckeWeil.Money.payLeft _ _ _ qq285 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq288)
     let qq290 := HeckeWeil.Money.scale 340282366920938463463374607431768211456005 qq101 + qq275
     let qq291 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848398761018851179511651198395428353504968704000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq290
     have qq292 := HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906495999999653399999999999999999999999999999999999999999999999999999894910257022004387232019483538988806351368486912 170141183460469231731687303715884105728000 1
     have qq293 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq133 _ qq292)
     have qq294 := HeckeWeil.Money.payLeft _ _ _ qq285 _ (HeckeWeil.Money.payLeft _ _ _ qq291 _ qq293)
     have qq295 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 21778071482940061661655974875633165533184000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1)) _ qq295
     have qq297 := HeckeWeil.Money.payRight _ _ _ qq245 _ (HeckeWeil.Money.payLeft _ _ _ qq290 _ qq296)
     let qq298 := qq245 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq290) + qq285
     have qq299 := HeckeWeil.Money.payScale 170141183460469231731687303715884105728000 128 qq298 (qq245 + qq291 + qq285) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq285 _ qq297)
     have qq300 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq289 qq294) (HeckeWeil.Money.payNeg _ _ _ _ qq299)
     let qq301 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848398761018851179511651198395428353504968704000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340282366920938463463374607431768211456000 (Real.log 1) + qq276
     have qq302 := HeckeWeil.Money.payScale 500 340282366920938463463374607431768211456 (qq134 + qq301 + qq285) qq298 (qq101 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq300
     have qq304 := HeckeWeil.Money.payLeft _ _ _ qq285 _ (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ qq301 qq108 _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 _ _ qq276 _
       (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ _ _ _ qq155)))
     have qq305 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848398761018851179511651198395428353504968704000 340282366920938463463374607431768211456000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1)) _ qq305
     have qq307 := HeckeWeil.Money.payRight _ _ _ qq108 _ (HeckeWeil.Money.payLeft _ _ _ qq276 _ qq306)
     let qq308 := qq108 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273180160000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1) + qq276)
     have qq309 := HeckeWeil.Money.payScale 170141183460469231731687303715884105728000 2
       (qq108 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999499999999999999999999999999999999999999999999999999999999848398761018851179511651198395428353504968704000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105728000 (Real.log 1) + qq276) + qq285) (qq308 + qq285) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq285 _ qq307)
     have qq310 := HeckeWeil.Money.payRight _ _ _ qq308 _ (@HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000 _ qq115 qq120 _ (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ _ qq110 _
       (@HeckeWeil.Money.payRight 170141183460469231731687303715884105728000 _ qq114 qq111 _ (HeckeWeil.Money.payLeft _ _ _ qq113 _ qq200))))
     have qq316 := fun (qq71 : qq27 = qq28 → 0 < qq3 → qq3 ≤ qq27 → 0 < qq28) (qq72 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq73 : qq28 ≤ qq3) (qq74 : Real.log (ParamV.P u) < qq75) (qq76 : qq77 ≤ Real.log (ParamV.P u)) (qq78 : qq3 ≤ qq27) (qq79 : qq75 = qq80 + Real.log (ParamV.g u)) (qq81 : qq27 = qq28) (qq82 : qq83 ≤ qq84) (qq85 : qq87 ≤ qq83)
       (qq88 : HeckeWeil.Money.scale 100000000 qq84 = HeckeWeil.Money.scale 1 qq89) (qq90 : ParamV.g u ≤ qq91) (qq92 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq83) (qq93 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq94 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq95 : Real.log 1 = 0) (qq96 : 0 ≤ qq86)
       (qq97 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq98 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq99 : qq77 = HeckeWeil.Money.scale 100 qq3) (qq100 : qq80 = -qq101) => have qq127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq122 (HeckeWeil.Money.payNeg _ _ _ _ qq126) (HeckeWeil.Money.weakenEq _ _ qq100) :);
       have qq138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq136 (HeckeWeil.Money.payRight _ _ _ qq135 _ qq137) (HeckeWeil.Money.flipEq _ _ qq99) :); have qq152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq149 qq151
       (@HeckeWeil.Money.flipEq _ _ qq98) :); have qq154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq150) (HeckeWeil.Money.payRight _ _ _ qq147 _ qq153) (@HeckeWeil.Money.flipEq _ _ qq97) :);
       have qq159 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 170141183460469231731687303715884105728000 _) (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq157) (HeckeWeil.Money.flipEq _ _ qq95) :);
       have qq160 := (HeckeWeil.Money.stepLL _ _ _ qq152 (HeckeWeil.Money.stepLL _ _ _ qq154 qq159) :); have qq161 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq127 qq138) qq160 :);
       have qq174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq169 qq173 (@HeckeWeil.Money.weakenEq _ _ qq88) :); have qq188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq177 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq180 qq187)
       (@HeckeWeil.Money.weakenEq qq75 _ qq79) :); have qq233 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq227 qq232 qq94 :); have qq248 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq241 qq247 qq93 :); have qq252 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq246 _ qq249) (HeckeWeil.Money.payRight _ _ _ qq246 _ qq251) qq92 :); have qq257 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq246 _ qq253)
       (HeckeWeil.Money.payRight _ _ _ qq246 _ qq256) qq85 :); have qq262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq246 _ qq259) (HeckeWeil.Money.payRight _ _ _ qq246 _ qq261) qq82 :);
       have qq269 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq246 _ qq263) qq268 qq76 :); have qq270 := (HeckeWeil.Money.stepLL _ _ _ qq257 (HeckeWeil.Money.stepLL _ _ _ qq262 qq269) :);
       have qq271 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq248 qq252) qq270 :); have qq274 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq268 qq273 qq74 :); have qq311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq304
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq309 qq310) qq72 :); have qq315 := (fun (qq102 : 0 < ParamV.g u) => have qq199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq191 qq198 (@HeckeWeil.Money.weakenEq qq109 _
       (@HeckeWeil.Money.DB.mulLogP qq86 qq3 (@HeckeWeil.Money.stepTL _ _ qq91 qq102 qq90))) :); have qq218 := (HeckeWeil.Money.protectCut _ qq217 (HeckeWeil.Money.stepTL _ _ _ qq102 qq90) qq96 :);
       have qq219 := (HeckeWeil.Money.DB.mulLogP _ _ (qq71 qq81 qq218 qq78) :); have qq220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq207 (HeckeWeil.Money.payRight _ _ _ qq205 _ qq211) (HeckeWeil.Money.flipEq _ _ qq219) :);
       have qq234 := (HeckeWeil.Money.stepLT _ _ _ qq199 (HeckeWeil.Money.stepLT _ _ _ qq220 qq233) :); have qq235 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq174 qq188) qq234 :);
       have qq282 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq278 qq281 (HeckeWeil.Money.DB.logPosLe _ _ qq102 qq90) :); have qq287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq283 qq286 (@HeckeWeil.Money.Bridge.cmpLe _ qq28 qq112
       (@HeckeWeil.Money.Bridge.right qq28) _ qq3 qq101 (HeckeWeil.Money.Bridge.right qq3) (qq71 qq81 qq218 qq78) qq73) :); have qq303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq302 (@HeckeWeil.Money.payLeft 500 _ _ qq285 qq3
       (@HeckeWeil.Money.payLeft 500 qq134 qq108 qq301 qq3 (HeckeWeil.Money.payLeft _ _ _ qq107 _ qq131))) (@HeckeWeil.Money.Bridge.tangent _ qq3 qq101 (HeckeWeil.Money.Bridge.right qq3) 128 qq218) :);
       have qq312 := (HeckeWeil.Money.stepLL _ _ _ qq287 (HeckeWeil.Money.stepLL _ _ _ qq303 qq311) :); have qq313 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq274 qq282) qq312 :);
       have qq314 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq161 qq235) (HeckeWeil.Money.stepTT _ _ _ qq271 qq313) :); (HeckeWeil.Money.crash _ qq314 :) :); (HeckeWeil.Money.refuteLt _ _ qq315 :)
     have qq321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq27)
     have qq322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq321
     have qq323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq27) _ (HeckeWeil.Money.payLeaf 1 1 qq28)
     have qq324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq323
     have qq330 := fun (qq317 : qq27 = qq28) (qq318 : 0 < qq3) (qq319 : qq3 ≤ qq27) => have qq325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq322 qq324 (HeckeWeil.Money.weakenEq _ _ qq317) :); have qq326 := (HeckeWeil.Money.stepLT _ _ _ qq325
       (@HeckeWeil.Money.payLt 0 _ _ _ _ qq3 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq318) :); have qq329 := (fun (qq320 : qq28 ≤ 0) =>
       have qq327 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq28 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq28 qq323) (@HeckeWeil.Money.payZero 1 _) qq320) (@HeckeWeil.Money.payLe 1 _ _ _ qq3 qq27
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq322 qq319) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq326 qq327) :) :); (HeckeWeil.Money.refuteLe _ _ qq329 :)
     have qq331 := HeckeWeil.Money.stepTL _ _ _ qq42 (HeckeWeil.Money.flipEq _ _ qq45)
     have qq332 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq331) qq64
     have qq333 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq331) qq64
     have qq334 := HeckeWeil.Money.DB.logPosLe _ _ qq331 (HeckeWeil.Money.weakenEq _ _ qq45)
     have qq336 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq21) (@HeckeWeil.Money.NormLemma.rr _))
       (@ParamV.y_big u))
     have qq337 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have qq338 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have qq339 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have qq340 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have qq341 := HeckeWeil.Money.NormLemma.tr _ _ _ qq338 (HeckeWeil.Money.NormLemma.tr _ _ _ qq339 qq340)
     have qq342 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq341
     have qq343 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq342) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have qq344 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq343
     have qq345 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have qq346 := HeckeWeil.Money.NormLemma.tr _ _ _ qq337 (HeckeWeil.Money.NormLemma.tr _ _ _ qq344 qq345)
     have qq347 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq346
     have qq348 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq22) qq347
     have qq349 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)) qq348
     have qq350 := HeckeWeil.Money.Translate.yes _ _ qq349 (ParamV.y_small u)
     have qq351 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq86)
     have qq352 := HeckeWeil.Money.Translate.yes _ _ qq351 (And.left (ParamV.steps_bounds u))
     have qq353 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq352
     have qq354 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq86) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
     have qq355 := HeckeWeil.Money.Translate.yes _ _ qq354 (And.right (ParamV.steps_bounds u))
     have qq356 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq22)
     have qq357 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq86)
     have qq358 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq362 := fun (qq1 : ¬ParamV.g u / ParamV.h u ≤ ParamV.P u) => have qq70 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq69 qq1) :); have qq335 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.stepLT _ _ _ qq65 qq70) :); have qq359 := (HeckeWeil.Money.protectCut _ qq316 (HeckeWeil.Money.protectCut _ qq330) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq4 2) HeckeWeil.Money.DB.onePos qq15) qq47 (HeckeWeil.Money.DB.logPosLt _ _ qq332 qq70) qq333 qq334 qq335 (HeckeWeil.Money.DB.rpLog _ _ _ qq40 qq41) (HeckeWeil.Money.DB.logPosLe _ _ qq336 qq350)
       (HeckeWeil.Money.DB.logPosLe _ _ qq353 qq355) (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq356) (HeckeWeil.Money.weakenEq _ qq91 (ParamV.g_eq u)) (@HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _
       (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq21) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)))
       (@ParamV.y_big u))) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq357 (@Real.log_exp _) qq358 (HeckeWeil.Money.DB.powLog qq2 100) (Real.log_inv qq3) :); have qq360 := (HeckeWeil.Money.protectCut _ qq61
       (HeckeWeil.Money.stepLT _ _ _ qq65 qq70) qq359 :); have qq361 := (HeckeWeil.Money.protectCut _ qq54 (HeckeWeil.Money.relax _ _ qq360) :); (HeckeWeil.Money.badPair _ _ qq48 qq361 :)
     exact Classical.byContradiction qq362)
  | none =>
    rw [cell, root, m.law_f u.base (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let qq2 := Real.log (Nat.cast (Param.r u.base))
                                 have qq3 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq2) _ (HeckeWeil.Money.payLeaf 1 1 (ParamV.g u))
                                 let qq4 := ParamV.g u + qq2
                                 have qq5 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.steps u) * qq2)) _ qq3
                                 have qq6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (ParamV.g u)) _ (HeckeWeil.Money.payLeaf 1 1 qq2)
                                 have qq7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.steps u) * qq2)) _ qq6
                                 have qq8 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr qq4)
                                 have qq9 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq5 qq7) qq8
                                 have qq10 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 qq2) _ (HeckeWeil.Money.payLeaf 1 1 (ParamV.g u))
                                 have qq11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.steps u) * qq2)) _ qq10
                                 have qq12 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ParamV.steps u) * qq2)
                                 have qq13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq4) _ qq12
                                 have qq14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.g u) + HeckeWeil.Money.scale 2 qq2) _ qq13
                                 have qq15 := HeckeWeil.Money.weakenEq _ (Nat.cast (ParamV.steps u) * qq2) (ParamV.g_eq u)
                                 have qq16 := HeckeWeil.Money.stepLL _ _ _ qq9 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq11 qq14 qq15)
                                 let qq18 := qq2⁻¹
                                 have qq22 := fun (qq17 : qq18 < 0) => have qq21 := (fun (qq19 : 0 ≤ qq2) => have qq20 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq2) qq19 :); (HeckeWeil.Money.absurdLe _ _ qq20 qq17 :) :);
                                   (HeckeWeil.Money.refuteLe _ _ qq21 :)
                                 let qq26 := qq18 * qq4
                                 have qq33 := fun (qq28 : qq26 < 0) (qq29 : 0 ≤ qq18) => have qq32 := (fun (qq30 : 0 ≤ qq4) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ qq29 qq30) qq28 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq32 :)
                                 have qq38 := fun (qq34 : 0 ≤ qq18) => have qq37 := (fun (qq35 : qq2 < 0) => have qq36 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.invSame qq2) qq35 :); (HeckeWeil.Money.absurdLt _ _ qq36 qq34 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ qq37 :)
                                 have qq43 := fun (qq23 : Nat.cast (ParamV.steps u) * qq2 ≤ ParamV.g u) (qq24 : @LE.le ℝ _ 0 (Nat.cast (ParamV.steps u))) (qq25 : qq26 < 0) => have qq42 := (fun (qq27 : 0 ≤ qq18) =>
                                   have qq39 := (HeckeWeil.Money.DB.mulNN _ _ qq24 (HeckeWeil.Money.protectCut _ qq38 qq27) :); have qq40 := (HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.stepLL _ _ _ qq39 qq23)
                                   (HeckeWeil.Money.protectCut _ qq38 qq27) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ qq33 qq25 qq27) qq40 :) :); (HeckeWeil.Money.refuteLe _ _ qq42 :)
                                 have qq44 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.steps u))
                                 have qq45 := HeckeWeil.Money.Translate.rdiv (ParamV.g u + ParamV.h u) (ParamV.h u)
                                 have qq46 := HeckeWeil.Money.NormLemma.tr _ (qq4 * qq18) _ qq45 (HeckeWeil.Money.NormLemma.ticomm qq4 qq18)
                                 have qq47 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq46
                                 have qq50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.g u)) _ (HeckeWeil.Money.payLeaf 1 1 qq2)
                                 have qq51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 (Nat.cast (ParamV.steps u) * qq2)) _ qq50
                                 have qq52 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 (ParamV.g u) + HeckeWeil.Money.scale 1 qq2 + (HeckeWeil.Money.scale 0 qq4 + HeckeWeil.Money.scale 2 (Nat.cast (ParamV.steps u) * qq2)))
                                 have qq59 := fun (qq54 : qq26 < 0) (qq55 : qq18 ≤ 0) => have qq58 := (fun (qq56 : qq4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBB _ _ qq55 qq56) qq54 :);
                                   (HeckeWeil.Money.refuteLe _ _ qq58 :)
                                 have qq66 := fun (qq62 : qq18 ≤ 0) => have qq65 := (fun (qq63 : 0 < qq2) => have qq64 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq2) qq63 :); (HeckeWeil.Money.absurdLt _ _ qq64 qq62 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ qq65 :)
                                 have qq69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq12
                                 have qq70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.g u) + HeckeWeil.Money.scale 1 qq2) _ qq69
                                 have qq71 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 (ParamV.g u) + HeckeWeil.Money.scale 1 qq2 + (HeckeWeil.Money.scale 1 qq4 + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.steps u) * qq2)))
                                 have qq74 := fun (qq1 : ¬0 ≤ (ParamV.g u + ParamV.h u) / ParamV.h u) => have qq48 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq47 qq1) :);
                                   have qq49 := (HeckeWeil.Money.protectCut _ qq43 (@HeckeWeil.Money.flipEq _ _ (ParamV.g_eq u)) (HeckeWeil.Money.Translate.nn _ _ qq44) qq48 :); have qq53 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq51 qq52
                                   (HeckeWeil.Money.protectCut _ qq22 qq49) :); have qq60 := (HeckeWeil.Money.protectCut _ qq59 qq48 (HeckeWeil.Money.relax _ _ qq49) :); have qq61 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq52
                                   (@HeckeWeil.Money.payRight 1 _ _ _ qq4 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 0 1 qq4))) qq60 :); have qq67 := (HeckeWeil.Money.protectCut _ qq66
                                   (HeckeWeil.Money.relax _ _ qq49) :); have qq68 := (HeckeWeil.Money.DB.mulNB _ _ (HeckeWeil.Money.Translate.nn _ _ qq44) qq67 :); have qq72 := (HeckeWeil.Money.stepTL _ _ _ qq61
                                   (HeckeWeil.Money.payLe _ _ _ _ _ _ qq70 qq71 qq68) :); have qq73 := (HeckeWeil.Money.stepLT _ _ _ qq16 (HeckeWeil.Money.stepTT _ _ _ qq53 qq72) :); (HeckeWeil.Money.crash _ qq73 :)
                                 exact Classical.byContradiction qq74))]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : ℝ := Nat.cast (Param.r u.base)
     let qq3 := Real.log qq2
     have qq4 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq10 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq14 := fun (qq5 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq6 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq8 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq5 :); have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq6 :); have qq13 := (fun (qq7 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq10 qq7 :); have qq12 := (HeckeWeil.Money.stepTT _ _ _ qq8 (HeckeWeil.Money.stepTT _ _ _ qq9 qq11) :);
       (HeckeWeil.Money.crash _ qq12 :) :); (HeckeWeil.Money.refuteLt _ _ qq13 :)
     have qq15 := HeckeWeil.Money.protectCut _ qq14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq16 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq4 2) HeckeWeil.Money.DB.onePos qq15
     have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq19 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq18
     have qq20 := HeckeWeil.Money.NormLemma.tr _ _ _ qq19 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq20
     let qq22 : ℝ := Nat.cast u.base.t
     have qq23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq21) (HeckeWeil.Money.NormLemma.rr qq22)
     have qq24 := HeckeWeil.Money.Translate.yes _ _ qq23 (Param.t_big u.base)
     have qq25 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq24
     let qq27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq22)
     let qq28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq22
     have qq31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq27) _ (HeckeWeil.Money.payLeaf 0 1 qq28)
     have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq31
     have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq28) _ (HeckeWeil.Money.payLeaf 1 1 qq27)
     have qq34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq33
     have qq39 := fun (qq26 : qq27 = qq28) (qq29 : qq27 ≤ qq3) => have qq35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq32 qq34 (HeckeWeil.Money.flipEq _ _ qq26) :); have qq38 := (fun (qq30 : qq3 < qq28) =>
       have qq36 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq27 qq3 qq34 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq29) (@HeckeWeil.Money.payLt 0 _ _ _ qq3 qq28
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq32 qq30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq35 qq36) :) :); (HeckeWeil.Money.refuteLt _ _ qq38 :)
     have qq40 := HeckeWeil.Money.NormLemma.ticomm qq22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq42 := HeckeWeil.Money.DB.rpPos _ qq22 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq22 qq22
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq22)))
     have qq44 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq43
     have qq45 := HeckeWeil.Money.Translate.yes _ _ qq44 (Param.r_eq u.base)
     have qq46 := HeckeWeil.Money.DB.logPosLe _ _ qq42 (HeckeWeil.Money.flipEq _ _ qq45)
     have qq47 := HeckeWeil.Money.protectCut _ qq39 (HeckeWeil.Money.DB.rpLog _ _ _ qq40 qq41) qq46
     have qq48 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq3) (HeckeWeil.Money.DB.mulPP _ _ qq16 qq25) qq47
     let qq50 := qq3⁻¹
     have qq54 := fun (qq49 : qq50 ≤ 0) => have qq53 := (fun (qq51 : 0 < qq3) => have qq52 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq3) qq51 :); (HeckeWeil.Money.absurdLt _ _ qq52 qq49 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq53 :)
     let qq56 := ParamV.g u + qq3
     let qq57 := qq50 * qq56
     have qq62 := fun (qq55 : 0 < qq57) (qq58 : qq56 ≤ 0) => have qq61 := (fun (qq59 : 0 ≤ qq50) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq59 qq58) qq55 :); (HeckeWeil.Money.refuteLe _ _ qq61 :)
     have qq63 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq2 qq2 _ _ (HeckeWeil.Money.NormLemma.rr qq2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq2 99))
     have qq64 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq63 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have qq65 := HeckeWeil.Money.Translate.yes _ _ qq64 (@And.left _ _ (@ParamV.P_bounds u))
     have qq66 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq2 50) qq65
     have qq67 := HeckeWeil.Money.Translate.rdiv (ParamV.g u + ParamV.h u) (ParamV.h u)
     have qq68 := HeckeWeil.Money.NormLemma.tr _ (qq56 * qq50) _ qq67 (HeckeWeil.Money.NormLemma.ticomm qq56 qq50)
     have qq69 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq68 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     let qq73 := Real.log qq3
     let qq74 := qq73 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq75 := qq22 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
     let qq76 := Real.log qq75
     let qq77 := Real.log qq28
     let qq78 := Real.log qq22
     let qq79 := Real.log (ParamV.P u)
     let qq80 := Real.log qq57
     let qq81 := Real.log (qq2 ^ 100)
     let qq82 := Real.log qq50
     let qq83 := Real.log qq56
     let qq84 := qq82 + qq83
     let qq85 := HeckeWeil.Money.scale 100000000 qq76
     let qq86 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq73
     let qq88 : ℝ := Nat.cast (ParamV.steps u)
     let qq89 := qq88 * qq3
     let qq90 := HeckeWeil.Money.scale 2 qq3
     let qq91 := HeckeWeil.Money.scale 2 qq89
     let qq115 := HeckeWeil.Money.scale 58970934187398635718202819467925431045326533 qq73
     let qq116 := HeckeWeil.Money.scale 1733 qq80
     have qq117 := HeckeWeil.Money.payLeft _ _ _ qq116 _ (HeckeWeil.Money.payLeaf 0 1733 qq82)
     have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
       (HeckeWeil.Money.payRight _ _ _ qq115 _ qq117)
     let qq119 := HeckeWeil.Money.scale 1733 qq79
     let qq120 := qq119 + HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq121 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + HeckeWeil.Money.scale 173300 qq3 + qq120
     let qq122 := HeckeWeil.Money.scale 1733 qq83
     let qq123 := Real.log qq89
     let qq124 := qq122 + HeckeWeil.Money.scale 1733 qq123 + (HeckeWeil.Money.scale 1733
       (Real.log qq88) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))))
     let qq125 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq77
     let qq126 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq78
     let qq127 := qq125 + qq126
     let qq128 := HeckeWeil.Money.scale 1733 qq81
     let qq129 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000 qq76
     let qq130 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq129
     let qq131 := qq124 + (qq127 + (qq128 + qq130))
     have qq132 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payRight _ _ _ qq121 _ qq118)
     have qq133 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 1733 qq73
     let qq134 := HeckeWeil.Money.scale 0 qq82
     have qq135 := HeckeWeil.Money.payLeft _ _ _ (qq134 + qq116) _ qq133
     have qq136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq135
     have qq137 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (HeckeWeil.Money.payRight _ _ _ qq121 _ qq136)
     let qq139 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq73
     let qq140 := qq139 + (qq134 + qq116)
     let qq141 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq140
     have qq142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1) _
       (HeckeWeil.Money.payLeaf 0 173300 qq3)
     have qq143 := HeckeWeil.Money.payLeft _ _ _ qq141 _ (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq142)
     let qq144 := HeckeWeil.Money.scale 0 qq3
     let qq145 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq144 + qq120
     let qq146 := qq145 + qq141
     have qq147 := HeckeWeil.Money.payScale 1733 100 (qq146 + qq131) (qq121 + qq141 + qq131) qq3 (HeckeWeil.Money.payLeft _ _ _ qq131 _ qq143)
     have qq148 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 1733 _ _ qq127 qq81 (@HeckeWeil.Money.payLeft 1733 qq128 _ qq130 qq81 (@HeckeWeil.Money.payLeaf 1733 1733 qq81)))
     have qq150 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq151 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq150)
     let qq152 := HeckeWeil.Money.scale 3466 qq81
     let qq153 := qq124 + (qq127 + (qq152 + qq130))
     have qq154 := HeckeWeil.Money.payLeft _ _ _ qq153 _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq151)
     let qq155 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + qq144
     let qq156 := qq155 + qq120
     let qq157 := qq156 + qq141
     let qq158 := qq157 + qq153
     have qq159 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532479999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq158 (qq146 + qq153) 1 qq154
     have qq160 := HeckeWeil.Money.payLeft _ _ _ qq141 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532479999998267 qq120 _ qq155 _
       (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532479999998267 _ _ qq119 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532479999998267 5897093418739863571820281946792543104532479999998267 _)))
     have qq161 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532479999998267 1 qq158 (qq155 + (qq119 + HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999996534
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq141 + qq153)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq153 _ qq160)
     have qq163 := HeckeWeil.Money.payRight _ _ _ qq127 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532479999998267 qq130 _ qq152 _
       (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532479999998267 _ _ qq129 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532479999998267 5897093418739863571820281946792543104532479999998267 _)))
     have qq164 := HeckeWeil.Money.payRight _ _ _ qq157 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq163)
     have qq167 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 58970934187398635718202819467925431045324800
       (Real.log 1)
     have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq167
     have qq169 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payLeft _ _ _ qq140 _ qq168)
     let qq170 := qq124 + (qq127 + (qq152 + (HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999996534 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq129)))
     have qq172 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000 qq76
     have qq173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999996534 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq172
     have qq174 := HeckeWeil.Money.payRight _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq173)
     let qq175 := qq156 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + qq140)
     have qq176 := HeckeWeil.Money.payRight _ _ _ qq175 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq174)
     let qq177 := HeckeWeil.Money.scale 0 qq76
     let qq178 := HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999996534 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq177
     let qq179 := qq152 + qq178
     let qq180 := qq127 + qq179
     let qq181 := qq175 + (qq124 + qq180)
     have qq182 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 100000000 qq181 (qq175 + qq170) qq76 qq176
     have qq183 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq127 _ qq179 qq78 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq126 _ qq125 qq78
       (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq78)))
     let qq184 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq78
     let qq185 := qq125 + qq184 + qq179
     let qq186 := qq124 + qq185
     have qq187 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1 qq181 (qq175 + qq186) qq78 (HeckeWeil.Money.payRight _ _ _ qq175 _ qq183)
     have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 1733 _ _ qq139 qq80 (@HeckeWeil.Money.payRight 1733 _ qq116 qq134 qq80 (@HeckeWeil.Money.payLeaf 0 1733 qq80)))
     have qq190 := HeckeWeil.Money.payLeft _ _ _ qq186 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq189)
     let qq191 := HeckeWeil.Money.scale 0 qq80
     have qq192 := HeckeWeil.Money.payLeft _ _ _ qq191 _ (HeckeWeil.Money.payLeaf 0 1733 qq82)
     have qq193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
       (HeckeWeil.Money.payRight _ _ _ qq139 _ qq192)
     have qq194 := HeckeWeil.Money.payLeft _ _ _ qq186 _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq193)
     have qq195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 qq123) _ (HeckeWeil.Money.payLeaf 1733 1733 qq83)
     have qq196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733
       (Real.log qq88) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq195
     let qq197 := HeckeWeil.Money.scale 1733 qq82
     let qq198 := qq197 + qq191
     let qq199 := qq156 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + (qq139 + qq198))
     have qq200 := HeckeWeil.Money.payRight _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq196)
     let qq202 := HeckeWeil.Money.scale 3466 qq83
     have qq203 := HeckeWeil.Money.payRight _ _ _ qq202 _ (HeckeWeil.Money.payLeaf 0 1733 qq123)
     have qq204 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733
       (Real.log qq88) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq203
     have qq205 := HeckeWeil.Money.payRight _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq204)
     let qq206 := HeckeWeil.Money.scale 0 qq123
     let qq207 := qq202 + qq206
     have qq208 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log qq88)
     have qq209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq208
     have qq210 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payRight _ _ _ qq207 _ qq209)
     let qq211 := HeckeWeil.Money.scale 3466 (Real.log qq88)
     let qq212 := qq211 + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq213 := qq207 + qq212
     have qq214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
       (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq133)
     have qq215 := HeckeWeil.Money.payLeft _ _ _ (qq213 + qq185) _ (HeckeWeil.Money.payRight _ _ _ qq156 _ qq214)
     have qq216 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq199 _ qq210) qq215
     have qq221 := fun (qq217 : 0 < qq50) => have qq220 := (fun (qq218 : qq3 ≤ 0) => have qq219 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame qq3) qq218 :); (HeckeWeil.Money.absurdLe _ _ qq219 qq217 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq220 :)
     have qq227 := fun (qq222 : 0 < qq57) (qq223 : 0 ≤ qq56) => have qq226 := (fun (qq224 : qq50 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq224 qq223) qq222 :); (HeckeWeil.Money.refuteLe _ _ qq226 :)
     have qq232 := HeckeWeil.Money.payLeft _ _ _ qq180 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ qq212 qq207 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ _ qq211 _
       (@HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 58970934187398635718202819467925431045324800 _)))
     let qq233 := qq115 + qq198
     let qq234 := qq156 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + qq233)
     have qq235 := HeckeWeil.Money.payRight _ _ _ qq213 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq127 _ qq179 qq78
       (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 qq126 qq184 qq125 qq78 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq78)))
     have qq236 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq234 _ qq232) (HeckeWeil.Money.payRight _ _ _ qq234 _ qq235)
     let qq237 := qq207 + (qq211 + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq238 := HeckeWeil.Money.payRight _ _ _ qq237 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq127 _ qq179 qq77 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq125 _ qq126 qq77
       (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq77)))
     have qq244 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq245 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1)) _ qq244
     have qq246 := HeckeWeil.Money.payRight _ _ _ qq156 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq245)
     let qq247 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq77
     let qq248 := qq247 + qq126
     let qq249 := qq237 + (qq248 + qq179)
     let qq250 := HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq233
     let qq251 := qq156 + qq250 + qq249
     have qq252 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999997500000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 10000 qq251 (qq234 + qq249) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq249 _ qq246)
     have qq253 := HeckeWeil.Money.payLeft _ _ _ qq250 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 qq155 _ qq120 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _ _ qq144 _
       (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _)))
     let qq254 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq144 + qq120
     let qq255 := qq254 + qq250
     have qq256 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999997500000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 6932 qq251 (qq255 + qq249) 1
       (HeckeWeil.Money.payLeft _ _ _ qq249 _ qq253)
     have qq258 := HeckeWeil.Money.payRight _ _ _ qq237 _ (@HeckeWeil.Money.payRight 1733 _ qq179 qq248 qq81 (@HeckeWeil.Money.payLeft 1733 qq128 qq152 qq178 qq81 (@HeckeWeil.Money.payLeaf 1733 1733 qq81)))
     have qq259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 1733 1733 qq79)
     have qq260 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq144) _ qq259
     let qq261 := qq128 + qq178
     let qq262 := qq248 + qq261
     let qq263 := qq237 + qq262
     have qq264 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq260)
     have qq266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 1733 qq198 _ qq115 qq80 (@HeckeWeil.Money.payRight 1733 qq191 qq116 qq197 qq80 (@HeckeWeil.Money.payLeaf 0 1733 qq80)))
     have qq267 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq254 _ qq266)
     have qq269 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq270 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq211 _ qq269)
     let qq271 := qq197 + qq116
     let qq272 := qq115 + qq271
     have qq273 := HeckeWeil.Money.payRight _ _ _ (qq254 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + qq272)) _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq270)
     have qq274 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067
       (Real.log 1)
     have qq275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq274
     have qq276 := HeckeWeil.Money.payRight _ _ _ qq254 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq275)
     let qq277 := qq207 + (qq211 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq278 := HeckeWeil.Money.payLeft _ _ _ (qq277 + qq262) _ qq276
     have qq284 := fun (qq279 : 0 < qq28) (qq280 : 0 ≤ qq22) => have qq283 := (fun (qq281 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq281 qq280) qq279 :);
       (HeckeWeil.Money.refuteLe _ _ qq283 :)
     have qq287 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq77
     have qq288 := HeckeWeil.Money.payLeft _ _ _ qq261 _ (HeckeWeil.Money.payLeft _ _ _ qq126 _ qq287)
     have qq289 := HeckeWeil.Money.payRight _ _ _ (qq254 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq272)) _ (HeckeWeil.Money.payRight _ _ _ qq277 _ qq288)
     have qq290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq115 _ qq271 qq73 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045326533 58970934187398635718202819467925431045324800 qq73))
     have qq291 := HeckeWeil.Money.payLeft _ _ _ (qq277 + (qq127 + qq261)) _ (HeckeWeil.Money.payRight _ _ _ qq254 _ qq290)
     have qq295 := HeckeWeil.Money.payRight _ _ _ qq127 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532479999998267 _ qq178 qq128 _
       (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532479999998267 _ _ qq177 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532479999998267 5897093418739863571820281946792543104532479999998267 _)))
     let qq296 := HeckeWeil.Money.scale 117941868374797271436405638935850862090651333 qq73 + qq271
     let qq297 := qq254 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq296)
     have qq298 := HeckeWeil.Money.payRight _ _ _ qq297 _ (HeckeWeil.Money.payRight _ _ _ qq277 _ qq295)
     have qq299 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532479999998267 qq76
     have qq300 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq299
     have qq301 := HeckeWeil.Money.payRight _ _ _ qq127 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq300)
     have qq302 := HeckeWeil.Money.payRight _ _ _ qq297 _ (HeckeWeil.Money.payRight _ _ _ qq277 _ qq301)
     have qq304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq115 _ qq271 qq73 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045326533 58970934187398635718202819467925431045324800 qq73))
     let qq305 := qq127 + (qq128 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999998267 qq76))
     let qq306 := qq277 + qq305
     have qq307 := HeckeWeil.Money.payLeft _ _ _ qq306 _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq304)
     let qq308 := HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq296
     have qq309 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324799999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
     have qq310 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq309)
     have qq311 := HeckeWeil.Money.payLeft _ _ _ qq306 _ (HeckeWeil.Money.payLeft _ _ _ qq308 _ qq310)
     have qq312 := HeckeWeil.Money.payLeaf 0 7548279575987025371929960891894455173801574400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1)) _ qq312
     have qq314 := HeckeWeil.Money.payRight _ _ _ qq254 _ (HeckeWeil.Money.payLeft _ _ _ qq296 _ qq313)
     let qq315 := qq297 + qq306
     have qq316 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 qq315 (qq254 + qq308 + qq306) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq306 _ qq314)
     have qq317 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq307 qq311) (HeckeWeil.Money.payNeg _ _ _ _ qq316)
     let qq318 := HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq272
     have qq319 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (qq145 + qq318 + qq306) qq315 qq74 qq317
     have qq321 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)
     have qq322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq321
     have qq323 := HeckeWeil.Money.payRight _ _ _ qq121 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq322)
     have qq324 := HeckeWeil.Money.payLeaf 7548279575987025371929960891894455173801574400 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq324
     have qq326 := HeckeWeil.Money.payRight _ _ _ qq121 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq325)
     let qq327 := qq121 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq272)
     have qq328 := HeckeWeil.Money.payScale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1
       (qq121 + (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq272) + qq306) (qq327 + qq306) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq306 _ qq326)
     have qq329 := HeckeWeil.Money.payLeft _ _ _ qq305 _
       (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ qq212 qq207 _
       (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ _ qq211 _
       (@HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _)))
     have qq330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq328 (HeckeWeil.Money.payRight _ _ _ qq327 _ qq329)
     have qq332 := HeckeWeil.Money.payRight _ _ _ qq327 _ (@HeckeWeil.Money.payLeft 1733 _ qq213 qq305 qq83 (@HeckeWeil.Money.payLeft 1733 _ qq207 qq212 qq83 (@HeckeWeil.Money.payLeft 1733 qq122 qq202 qq206 qq83
       (HeckeWeil.Money.payLeaf 1733 1733 qq83))))
     have qq333 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 1733 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq334 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq333
     have qq335 := HeckeWeil.Money.payRight _ _ _ qq121 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq334)
     let qq336 := qq122 + qq206 + qq212 + qq305
     let qq337 := qq121 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq272)
     have qq338 := HeckeWeil.Money.payScale 1733 1 (qq327 + qq336) (qq337 + qq336) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq336 _ qq335)
     have qq339 := HeckeWeil.Money.payRight _ _ _ qq337 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq305 qq123 (@HeckeWeil.Money.payLeft 1733 _ _ qq212 qq123 (@HeckeWeil.Money.payRight 1733 qq206 _ qq122 qq123
       (HeckeWeil.Money.payLeaf 0 1733 qq123))))
     have qq345 := fun (qq340 : qq86 < qq83) (qq341 : 0 < qq56) => have qq344 := (fun (qq342 : qq56 ≤ qq90) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq56 qq83 (HeckeWeil.Money.Bridge.right qq56) _ qq90 qq86
       (@HeckeWeil.Money.Bridge.dyadic _ qq3 qq73 (HeckeWeil.Money.Bridge.right qq3) 1) qq341 qq342) qq340 :); (HeckeWeil.Money.refuteLe _ _ qq344 :)
     have qq350 := HeckeWeil.Money.payRight _ _ _ qq127 _ (@HeckeWeil.Money.payRight 1733 _ qq130 qq128 qq76 (@HeckeWeil.Money.payRight 1733 _ qq129 _ qq76
       (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532479999998267 1733 qq76)))
     have qq351 := HeckeWeil.Money.payRight _ _ _ qq337 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq350)
     have qq357 := fun (qq71 : qq27 = qq28 → 0 < qq3 → qq3 ≤ qq27 → 0 < qq28) (qq72 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq74 ≤ qq3 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq76 → qq77 ≤ qq73 → Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → qq77 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq78 → qq79 < qq80 → qq81 ≤ qq79 → qq80 = qq84 → qq85 = HeckeWeil.Money.scale 1 qq78 → HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq81 = HeckeWeil.Money.scale 100 qq3 → qq82 = -qq73 → qq86 < qq83)
       (qq87 : qq56 = qq56 → ParamV.g u = qq89 → qq90 < qq56 → qq56 ≤ qq91) (qq92 : Real.log qq88 ≤ qq76) (qq93 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq94 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq76) (qq95 : qq28 ≤ qq3)
       (qq96 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 1) (qq97 : qq79 < qq80) (qq98 : qq81 ≤ qq79) (qq99 : qq3 ≤ qq27) (qq100 : qq80 = qq84) (qq101 : qq27 = qq28) (qq102 : qq85 = HeckeWeil.Money.scale 1 qq78) (qq103 : 0 < qq57)
       (qq104 : 0 < qq88) (qq105 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq106 : Real.log 1 = 0) (qq107 : 0 ≤ qq22) (qq108 : ParamV.g u = qq89) (qq109 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq110 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq111 : qq81 = HeckeWeil.Money.scale 100 qq3) (qq112 : qq56 = qq56) (qq113 : qq82 = -qq73) => have qq138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq132 (HeckeWeil.Money.payNeg _ _ _ _ qq137) (HeckeWeil.Money.weakenEq _ _ qq113) :);
       have qq149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq147 (HeckeWeil.Money.payRight _ _ _ qq146 _ qq148) (HeckeWeil.Money.flipEq _ _ qq111) :); have qq162 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq159 qq161
       (@HeckeWeil.Money.flipEq _ _ qq110) :); have qq165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq153 _ qq160) qq164 (@HeckeWeil.Money.flipEq _ _ qq109) :); have qq166 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq138 qq149) (HeckeWeil.Money.stepLL _ _ _ qq162 qq165) :); have qq171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _)
       (HeckeWeil.Money.payLeft _ _ _ qq170 _ qq169) (HeckeWeil.Money.flipEq _ _ qq106) :); have qq188 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq182 qq187 (HeckeWeil.Money.weakenEq _ _ qq102) :);
       have qq201 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq190 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq194 qq200) (HeckeWeil.Money.weakenEq _ _ qq100) :); have qq257 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq252 qq256 qq105 :);
       have qq265 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq255 _ qq258) qq264 qq98 :); have qq268 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq264 qq267 qq97 :);
       have qq303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq298 qq302 qq94 :); have qq331 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq306 _ qq323) qq330 qq93 :); have qq352 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1733 _ _ qq337 _ (@HeckeWeil.Money.payLeft 1733 qq124 _ qq305 _ (@HeckeWeil.Money.payRight 1733 _ qq212 _ _ qq209))) qq351 qq92 :); have qq356 := (fun (qq114 : 0 < qq56) =>
       have qq228 := (HeckeWeil.Money.protectCut _ qq227 qq103 (HeckeWeil.Money.relax _ _ qq114) :); have qq229 := (HeckeWeil.Money.DB.mulPP _ _ qq104 (HeckeWeil.Money.protectCut _ qq221 qq228) :);
       have qq230 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq229) :); have qq231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq205 qq216 qq230 :); have qq239 := (qq71 qq101
       (HeckeWeil.Money.protectCut _ qq221 qq228) qq99 :); have qq240 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq239) :); have qq241 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq236
       (HeckeWeil.Money.payRight _ _ _ qq234 _ qq238) qq240 :); have qq242 := (HeckeWeil.Money.stepLL _ _ _ qq201 (HeckeWeil.Money.stepLL _ _ _ qq231 qq241) :); have qq243 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq171 qq188) qq242 :); have qq285 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq4 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ qq284 qq239 qq107) qq96 :);
       have qq286 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq273 qq278 qq285 :); have qq292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 qq291 (@HeckeWeil.Money.Bridge.cmpLe _ qq28 qq77 (@HeckeWeil.Money.Bridge.right qq28) _ qq3 qq73
       (HeckeWeil.Money.Bridge.right qq3) qq239 qq95) :); have qq293 := (HeckeWeil.Money.stepTT _ _ _ qq268 (HeckeWeil.Money.stepTL _ _ _ qq286 qq292) :); have qq294 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepTL _ _ _ qq257 qq265) qq293 :); have qq320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq319 (@HeckeWeil.Money.payLeft 173300 _ _ qq306 qq3 (@HeckeWeil.Money.payLeft 173300 qq145 qq121 qq318 qq3
       (HeckeWeil.Money.payLeft _ _ _ qq120 _ qq142))) (@HeckeWeil.Money.Bridge.tangent _ qq3 qq73 (HeckeWeil.Money.Bridge.right qq3) 128 (HeckeWeil.Money.protectCut _ qq221 qq228)) :); have qq346 := (qq72 qq93
       (@HeckeWeil.Money.Bridge.tangent _ qq3 qq73 (HeckeWeil.Money.Bridge.right qq3) 128 (HeckeWeil.Money.protectCut _ qq221 qq228)) qq94 (@HeckeWeil.Money.Bridge.cmpLe _ qq28 qq77 (@HeckeWeil.Money.Bridge.right qq28) _ qq3 qq73
       (HeckeWeil.Money.Bridge.right qq3) qq239 qq95) qq285 (HeckeWeil.Money.DB.mulLogP _ _ qq239) qq97 qq98 qq100 qq102 qq105 qq106 qq109 qq110 qq111 qq113 :); have qq347 := (qq87 qq112 qq108
       (HeckeWeil.Money.protectCut _ qq345 qq346 qq114) :); have qq348 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq56) _ qq91 _ (@HeckeWeil.Money.Bridge.dyadic _ qq89 qq123
       (@HeckeWeil.Money.Bridge.right qq89) 1) qq114 qq347 :); have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq332 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq338 qq339) qq348 :); have qq353 := (HeckeWeil.Money.stepTL _ _ _ qq331
       (HeckeWeil.Money.stepLL _ _ _ qq349 qq352) :); have qq354 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq303 qq320) qq353 :); have qq355 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq166 qq243)
       (HeckeWeil.Money.stepTT _ _ _ qq294 qq354) :); (HeckeWeil.Money.crash _ qq355 :) :); (HeckeWeil.Money.refuteLt _ _ qq356 :)
     have qq362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq27)
     have qq363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq362
     have qq364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq27) _ (HeckeWeil.Money.payLeaf 1 1 qq28)
     have qq365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq364
     have qq371 := fun (qq358 : qq27 = qq28) (qq359 : 0 < qq3) (qq360 : qq3 ≤ qq27) => have qq366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq363 qq365 (HeckeWeil.Money.weakenEq _ _ qq358) :); have qq367 := (HeckeWeil.Money.stepLT _ _ _ qq366
       (@HeckeWeil.Money.payLt 0 _ _ _ _ qq3 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ qq90 _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq359) :); have qq370 := (fun (qq361 : qq28 ≤ 0) =>
       have qq368 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq28 _ (@HeckeWeil.Money.payRight 1 _ _ qq90 qq28 qq364) (@HeckeWeil.Money.payZero 1 _) qq361) (@HeckeWeil.Money.payLe 1 _ _ _ qq3 qq27
       (@HeckeWeil.Money.payLeft 1 _ qq90 _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq363 qq360) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq367 qq368) :) :); (HeckeWeil.Money.refuteLe _ _ qq370 :)
     let qq389 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq125
     let qq390 := qq116 + qq122 + qq389
     let qq391 := qq126 + qq128
     let qq392 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq129
     let qq393 := qq391 + qq392
     let qq394 := qq390 + qq393
     let qq395 := qq119 + HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq396 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + HeckeWeil.Money.scale 173300 qq3 + qq395
     have qq397 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payLeaf 0 1733 qq82)
     have qq398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq397
     have qq399 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payRight _ _ _ qq396 _ qq398)
     have qq400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
       (HeckeWeil.Money.payLeft _ _ _ qq134 _ qq133)
     have qq401 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payRight _ _ _ qq396 _ qq400)
     let qq403 := qq139 + qq134
     let qq404 := HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1) + qq403
     have qq405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1) _
       (HeckeWeil.Money.payLeaf 0 173300 qq3)
     have qq406 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq395 _ qq405)
     let qq407 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq144 + qq395
     let qq408 := qq407 + qq404
     have qq409 := HeckeWeil.Money.payScale 1733 100 (qq408 + qq394) (qq396 + qq404 + qq394) qq3 (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq406)
     have qq410 := HeckeWeil.Money.payRight _ _ _ qq390 _ (@HeckeWeil.Money.payLeft 1733 qq391 _ qq392 qq81 (@HeckeWeil.Money.payRight 1733 qq128 qq152 qq126 qq81 (@HeckeWeil.Money.payLeaf 1733 1733 qq81)))
     have qq412 := HeckeWeil.Money.payLeft _ _ _ qq404 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq155 _ qq395 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq144 _
       (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let qq413 := qq126 + qq152
     let qq414 := qq390 + (qq413 + qq392)
     let qq415 := qq155 + qq395
     let qq416 := qq415 + qq404
     let qq417 := qq416 + qq414
     have qq418 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq417 (qq408 + qq414) 1
       (HeckeWeil.Money.payLeft _ _ _ qq414 _ qq412)
     have qq419 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 qq395 _ qq155 _
       (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 _ _ qq119 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000 5897093418739863571820281946792543104532480000000000 _)))
     have qq420 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480000000000 1 qq417 (qq155 + (qq119 + HeckeWeil.Money.scale 11794186837479727143640563893585086209064960000000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq404 + qq414)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq414 _ qq419)
     have qq422 := HeckeWeil.Money.payRight _ _ _ qq390 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 qq392 _ qq413 _
       (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000 _ _ qq129 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000 5897093418739863571820281946792543104532480000000000 _)))
     have qq425 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 58970934187398635718202819467925431045324800
       (Real.log 1)
     have qq426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq425
     have qq427 := HeckeWeil.Money.payRight _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq403 _ qq426)
     let qq428 := qq390 + (qq413 + (HeckeWeil.Money.scale 11794186837479727143640563893585086209064960000000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq129))
     let qq430 := qq415 + (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + qq403)
     have qq431 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11794186837479727143640563893585086209064960000000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq172
     have qq432 := HeckeWeil.Money.payRight _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq413 _ qq431)
     let qq433 := HeckeWeil.Money.scale 11794186837479727143640563893585086209064960000000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq177
     let qq434 := qq413 + qq433
     let qq435 := qq430 + (qq390 + qq434)
     have qq436 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 100000000 qq435 (qq430 + qq428) qq76 (HeckeWeil.Money.payRight _ _ _ qq430 _ qq432)
     have qq437 := HeckeWeil.Money.payRight _ _ _ qq390 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq413 _ qq433 qq78
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq126 qq184 qq152 qq78 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq78)))
     let qq438 := qq184 + qq152 + qq433
     have qq439 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1 qq435 (qq430 + (qq390 + qq438)) qq78 (HeckeWeil.Money.payRight _ _ _ qq430 _ qq437)
     have qq441 := HeckeWeil.Money.payLeft _ _ _ qq438 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq389 qq80 (@HeckeWeil.Money.payLeft 1733 qq191 qq116 qq122 qq80 (@HeckeWeil.Money.payLeaf 0 1733 qq80)))
     have qq442 := HeckeWeil.Money.payRight _ _ _ qq139 _ (HeckeWeil.Money.payLeaf 0 1733 qq82)
     have qq443 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1)) _ qq442
     have qq444 := HeckeWeil.Money.payLeft _ _ _ (qq191 + qq122 + qq389 + qq438) _ (HeckeWeil.Money.payRight _ _ _ qq415 _ qq443)
     let qq445 := qq139 + qq197
     let qq446 := qq415 + (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1) + qq445)
     have qq447 := HeckeWeil.Money.payRight _ _ _ qq446 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq438 qq83 (@HeckeWeil.Money.payLeft 1733 _ _ qq389 qq83 (@HeckeWeil.Money.payRight 1733 qq122 qq202 qq191 qq83
       (HeckeWeil.Money.payLeaf 1733 1733 qq83))))
     let qq449 := qq191 + qq202
     have qq450 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 58970934187398635718202819467925431045324800
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq451 := HeckeWeil.Money.payRight _ _ _ qq449 _ (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq450)
     have qq452 := HeckeWeil.Money.payRight _ _ _ qq446 _ (HeckeWeil.Money.payLeft _ _ _ qq434 _ qq451)
     have qq453 := HeckeWeil.Money.payRight _ _ _ (qq449 + qq389) _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq413 _ qq433 qq78
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq126 qq184 qq152 qq78 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq78)))
     have qq454 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq452 (HeckeWeil.Money.payRight _ _ _ qq446 _ qq453)
     have qq455 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq287
     have qq456 := HeckeWeil.Money.payLeft _ _ _ qq434 _ (HeckeWeil.Money.payRight _ _ _ qq449 _ qq455)
     have qq459 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq460 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
       (Real.log 1)) _ qq459
     have qq461 := HeckeWeil.Money.payRight _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq460)
     let qq462 := qq449 + (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq247)
     let qq463 := qq462 + qq434
     let qq464 := HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq445
     let qq465 := qq415 + qq464 + qq463
     have qq466 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 10000 qq465 (qq446 + qq463) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq463 _ qq461)
     have qq467 := HeckeWeil.Money.payLeft _ _ _ qq464 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 qq155 _ qq395 _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _ _ qq144 _
       (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _)))
     let qq468 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq144 + qq395
     let qq469 := qq468 + qq464
     have qq470 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 6932 qq465 (qq469 + qq463) 1
       (HeckeWeil.Money.payLeft _ _ _ qq463 _ qq467)
     have qq472 := HeckeWeil.Money.payRight _ _ _ qq126 _ (HeckeWeil.Money.payLeaf 1733 1733 qq81)
     have qq473 := HeckeWeil.Money.payRight _ _ _ qq462 _ (HeckeWeil.Money.payLeft _ _ _ qq433 _ qq472)
     let qq474 := qq391 + qq433
     have qq475 := HeckeWeil.Money.payLeft _ _ _ (qq462 + qq474) _ (@HeckeWeil.Money.payLeft 1733 qq468 _ qq464 qq79 (@HeckeWeil.Money.payRight 1733 qq395 _ _ qq79 (@HeckeWeil.Money.payLeft 1733 qq119 _ _ qq79
       (HeckeWeil.Money.payLeaf 1733 1733 qq79))))
     have qq477 := HeckeWeil.Money.payLeft _ _ _ qq202 _ (HeckeWeil.Money.payLeaf 0 1733 qq80)
     have qq478 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq247) _ qq477
     have qq479 := HeckeWeil.Money.payRight _ _ _ qq469 _ (HeckeWeil.Money.payLeft _ _ _ qq474 _ qq478)
     let qq481 := qq116 + qq202
     have qq482 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq483 := HeckeWeil.Money.payRight _ _ _ qq481 _ (HeckeWeil.Money.payLeft _ _ _ qq247 _ qq482)
     have qq484 := HeckeWeil.Money.payRight _ _ _ qq469 _ (HeckeWeil.Money.payLeft _ _ _ qq474 _ qq483)
     have qq485 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017099067
       (Real.log 1)
     have qq486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq485
     have qq487 := HeckeWeil.Money.payRight _ _ _ qq468 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq486)
     have qq488 := HeckeWeil.Money.payLeft _ _ _ (qq481 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq247) + qq474) _ qq487
     have qq491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq287
     have qq492 := HeckeWeil.Money.payLeft _ _ _ qq474 _ (HeckeWeil.Money.payRight _ _ _ qq481 _ qq491)
     have qq493 := HeckeWeil.Money.payRight _ _ _ (qq468 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq445)) _ qq492
     have qq494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq139 _ qq197 qq73 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq73))
     let qq495 := qq481 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq125)
     have qq496 := HeckeWeil.Money.payLeft _ _ _ (qq495 + qq474) _ (HeckeWeil.Money.payRight _ _ _ qq468 _ qq494)
     have qq498 := HeckeWeil.Money.payRight _ _ _ qq495 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 _ qq433 qq391 _
       (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000 _ _ qq177 _ (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000 5897093418739863571820281946792543104532480000000000 _)))
     let qq499 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq73 + qq197
     let qq500 := qq468 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq499)
     have qq501 := HeckeWeil.Money.payRight _ _ _ qq500 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 _ qq393 qq495 qq76
       (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 _ qq392 qq391 qq76 (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480000000000 qq177 qq129 _ qq76 qq172)))
     have qq503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 qq139 _ qq197 qq73 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq73))
     let qq504 := qq495 + qq393
     have qq505 := HeckeWeil.Money.payLeft _ _ _ qq504 _ (HeckeWeil.Money.payRight _ _ _ qq407 _ qq503)
     let qq506 := HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq499
     have qq507 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000000000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
     have qq508 := HeckeWeil.Money.payLeft _ _ _ qq395 _ (HeckeWeil.Money.payLeft _ _ _ qq144 _ qq507)
     have qq509 := HeckeWeil.Money.payLeft _ _ _ qq504 _ (HeckeWeil.Money.payLeft _ _ _ qq506 _ qq508)
     have qq510 := HeckeWeil.Money.payLeft _ _ _ qq504 _ (@HeckeWeil.Money.payRight 7548279575987025371929960891894455173801574400 _ qq506 qq468 _ (@HeckeWeil.Money.payLeft 7548279575987025371929960891894455173801574400 _ _ qq499 _
       (@HeckeWeil.Money.payLeft 7548279575987025371929960891894455173801574400 _ _ _ _ qq312)))
     let qq511 := qq500 + qq504
     have qq512 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 qq511 (qq468 + qq506 + qq504) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq510
     have qq513 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq505 qq509) (HeckeWeil.Money.payNeg _ _ _ _ qq512)
     let qq514 := HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124847734
       (Real.log 1) + qq445
     have qq515 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (qq407 + qq514 + qq504) qq511 qq74 qq513
     have qq517 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)
     have qq518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq517
     have qq519 := HeckeWeil.Money.payRight _ _ _ qq396 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq518)
     have qq520 := HeckeWeil.Money.payLeaf 7548279575987025371929960891894455173801574400 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq521 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq520
     have qq522 := HeckeWeil.Money.payRight _ _ _ qq396 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq521)
     let qq523 := qq396 + (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq445)
     have qq524 := HeckeWeil.Money.payScale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 1
       (qq396 + (HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq445) + qq504) (qq523 + qq504) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq504 _ qq522)
     have qq525 := HeckeWeil.Money.payLeft _ _ _ qq393 _
       (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ qq389 qq481 _
       (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _ _ qq125 _
       (@HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 _)))
     have qq526 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq524 (HeckeWeil.Money.payRight _ _ _ qq523 _ qq525)
     have qq528 := HeckeWeil.Money.payRight _ _ _ qq523 _ (@HeckeWeil.Money.payLeft 1733 qq390 _ qq393 qq83 (@HeckeWeil.Money.payLeft 1733 _ qq481 qq389 qq83 (@HeckeWeil.Money.payRight 1733 qq122 qq202 qq116 qq83
       (HeckeWeil.Money.payLeaf 1733 1733 qq83))))
     have qq529 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052863998267 1733 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq530 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1)) _ qq529
     have qq531 := HeckeWeil.Money.payRight _ _ _ qq396 _ (HeckeWeil.Money.payLeft _ _ _ qq445 _ qq530)
     have qq532 := HeckeWeil.Money.payScale 1733 1 (qq523 + qq394)
       (qq396 + (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867
       (Real.log 1) + qq445) + qq394) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq531)
     have qq533 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062423867 (Real.log 1)) _
       (HeckeWeil.Money.payLeft _ _ _ qq197 _ qq133)
     have qq534 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payRight _ _ _ qq396 _ qq533)
     have qq540 := fun (qq372 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq373 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq74 ≤ qq3) (qq374 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq76) (qq375 : qq77 ≤ qq73) (qq376 : Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (qq377 : qq77 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq78) (qq378 : qq79 < qq80) (qq379 : qq81 ≤ qq79) (qq380 : qq80 = qq84)
       (qq381 : qq85 = HeckeWeil.Money.scale 1 qq78) (qq382 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq383 : Real.log 1 = 0) (qq384 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq385 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq386 : qq81 = HeckeWeil.Money.scale 100 qq3) (qq387 : qq82 = -qq73) => have qq402 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq399 (HeckeWeil.Money.payNeg _ _ _ _ qq401) (HeckeWeil.Money.weakenEq _ _ qq387) :);
       have qq411 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq409 (HeckeWeil.Money.payRight _ _ _ qq408 _ qq410) (HeckeWeil.Money.flipEq _ _ qq386) :); have qq421 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq418 qq420
       (@HeckeWeil.Money.flipEq _ _ qq385) :); have qq423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq414 _ qq419) (HeckeWeil.Money.payRight _ _ _ qq416 _ qq422) (@HeckeWeil.Money.flipEq _ _ qq384) :);
       have qq424 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq402 qq411) (HeckeWeil.Money.stepLL _ _ _ qq421 qq423) :); have qq429 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045324800 _) (HeckeWeil.Money.payLeft _ _ _ qq428 _ qq427) (HeckeWeil.Money.flipEq _ _ qq383) :); have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq436 qq439
       (HeckeWeil.Money.weakenEq _ _ qq381) :); have qq448 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq430 _ qq441) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq444 qq447) (HeckeWeil.Money.weakenEq _ _ qq380) :);
       have qq457 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq454 (HeckeWeil.Money.payRight _ _ _ qq446 _ qq456) (@HeckeWeil.Money.flipEq qq77 _ qq377) :); have qq458 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq429 qq440)
       (HeckeWeil.Money.stepLL _ _ _ qq448 qq457) :); have qq471 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq466 qq470 qq382 :); have qq476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq469 _ qq473) qq475 qq379 :);
       have qq480 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq475 qq479 qq378 :); have qq489 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq484 qq488 qq376 :); have qq490 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq471 qq476)
       (HeckeWeil.Money.stepTT _ _ _ qq480 qq489) :); have qq497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq493 qq496 qq375 :); have qq502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq500 _ qq498) qq501 qq374 :);
       have qq516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq515 (@HeckeWeil.Money.payLeft 173300 _ _ qq504 qq3 (@HeckeWeil.Money.payLeft 173300 qq407 qq396 qq514 qq3 (HeckeWeil.Money.payLeft _ _ _ qq395 _ qq405))) qq373 :);
       have qq527 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq504 _ qq519) qq526 qq372 :); have qq539 := (fun (qq388 : qq83 ≤ qq86) => have qq535 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq528
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq532 qq534) qq388 :); have qq536 := (HeckeWeil.Money.stepLT _ _ _ qq516 (HeckeWeil.Money.stepTL _ _ _ qq527 qq535) :); have qq537 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq497 qq502) qq536 :); have qq538 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq424 qq458) (HeckeWeil.Money.stepTT _ _ _ qq490 qq537) :); (HeckeWeil.Money.crash _ qq538 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq539 :)
     have qq545 := HeckeWeil.Money.payLeft _ _ _ qq90 _ (HeckeWeil.Money.payLeaf 2 2 (ParamV.g u))
     have qq546 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq56 + qq91) _ qq545
     have qq547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (ParamV.g u)) _ (HeckeWeil.Money.payLeaf 2 2 qq3)
     have qq548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq56 + qq91) _ qq547
     have qq550 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 qq3) _ (HeckeWeil.Money.payLeaf 2 2 (ParamV.g u))
     have qq551 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq56 + qq91) _ qq550
     have qq552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq56) _ (HeckeWeil.Money.payLeaf 2 2 qq89)
     have qq553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (ParamV.g u) + HeckeWeil.Money.scale 4 qq3) _ qq552
     let qq555 := HeckeWeil.Money.scale 2 (ParamV.g u) + qq90
     let qq556 := HeckeWeil.Money.scale 4 qq89
     let qq557 := HeckeWeil.Money.scale 0 qq56 + qq556
     have qq558 := HeckeWeil.Money.payScale 1 2 (qq555 + qq557) (HeckeWeil.Money.scale 2 (ParamV.g u) + HeckeWeil.Money.scale 4 qq3 + qq557) qq3 (@HeckeWeil.Money.payLeft 2 _ _ _ qq3 (@HeckeWeil.Money.payRight 2 qq90 _ _ qq3
       (HeckeWeil.Money.payLeaf 2 2 qq3)))
     have qq559 := HeckeWeil.Money.payRight _ _ _ qq555 _ (@HeckeWeil.Money.payLeft 1 _ _ qq556 qq56 (@HeckeWeil.Money.payLeaf 0 1 qq56))
     have qq564 := fun (qq541 : qq56 = qq56) (qq542 : ParamV.g u = qq89) (qq543 : qq90 < qq56) => have qq549 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq56 (@HeckeWeil.Money.payLeft 2 _ _ qq91 qq56
       (@HeckeWeil.Money.payLeaf 0 2 qq56))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq546 qq548) (HeckeWeil.Money.weakenEq _ _ qq541) :); have qq554 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq551 qq553 (HeckeWeil.Money.weakenEq _ _ qq542) :);
       have qq560 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq558 qq559 qq543 :); have qq563 := (fun (qq544 : qq91 < qq56) => have qq561 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq89
       (@HeckeWeil.Money.payRight 2 _ _ qq555 qq89 (@HeckeWeil.Money.payRight 2 qq91 qq556 _ qq89 (HeckeWeil.Money.payLeaf 2 2 qq89)))) (@HeckeWeil.Money.payRight 1 _ _ qq555 qq56 (@HeckeWeil.Money.payLeft 1 _ _ qq91 qq56
       (@HeckeWeil.Money.payLeaf 1 1 qq56))) qq544 :); have qq562 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq549 qq554) (HeckeWeil.Money.stepTT _ _ _ qq560 qq561) :); (HeckeWeil.Money.crash _ qq562 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq563 :)
     have qq565 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq88)
     have qq566 := HeckeWeil.Money.Translate.yes _ _ qq565 (And.left (ParamV.steps_bounds u))
     have qq567 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq566
     let qq569 : ℝ := Nat.cast u.Y
     have qq572 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq75) _ (HeckeWeil.Money.payLeaf 0 1 qq569)
     have qq573 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq88) _ qq572
     have qq574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq569) _ (HeckeWeil.Money.payLeaf 1 1 qq75)
     have qq575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq88) _ qq574
     have qq580 := fun (qq568 : qq569 ≤ qq75) (qq570 : qq88 ≤ qq569) => have qq576 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq573 qq575 qq568 :); have qq579 := (fun (qq571 : qq75 < qq88) => have qq577 := (HeckeWeil.Money.stepTL _ _ _
       (@HeckeWeil.Money.payLt 0 _ _ _ qq75 qq88 qq575 (@HeckeWeil.Money.payLeft 1 _ _ _ qq88 (@HeckeWeil.Money.payLeaf 1 1 qq88)) qq571) (@HeckeWeil.Money.payLe 1 _ _ _ qq88 qq569 (@HeckeWeil.Money.payLeft 1 _ _ _ qq88
       (@HeckeWeil.Money.payLeaf 1 1 qq88)) qq573 qq570) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq576 qq577) :) :); (HeckeWeil.Money.refuteLt _ _ qq579 :)
     have qq581 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have qq582 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have qq583 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have qq584 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have qq585 := HeckeWeil.Money.NormLemma.tr _ _ _ qq582 (HeckeWeil.Money.NormLemma.tr _ _ _ qq583 qq584)
     have qq586 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq585
     have qq587 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq586) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have qq588 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq587
     have qq589 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have qq590 := HeckeWeil.Money.NormLemma.tr _ _ _ qq581 (HeckeWeil.Money.NormLemma.tr _ _ _ qq588 qq589)
     have qq591 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq590
     have qq592 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq22) qq591
     have qq593 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq569) qq592
     have qq594 := HeckeWeil.Money.Translate.yes _ _ qq593 (ParamV.y_small u)
     have qq595 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq88) (HeckeWeil.Money.NormLemma.rr qq569)
     have qq596 := HeckeWeil.Money.Translate.yes _ _ qq595 (And.right (ParamV.steps_bounds u))
     have qq597 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq88) _ _ _ (HeckeWeil.Money.Bridge.right qq75) qq567 (HeckeWeil.Money.protectCut _ qq580 qq594 qq596)
     have qq603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have qq607 := fun (qq598 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq599 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq601 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq598 :);
       have qq602 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq599 :); have qq606 := (fun (qq600 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have qq604 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq603 qq600 :);
       have qq605 := (HeckeWeil.Money.stepTT _ _ _ qq601 (HeckeWeil.Money.stepTL _ _ _ qq602 qq604) :); (HeckeWeil.Money.crash _ qq605 :) :); (HeckeWeil.Money.refuteLe _ _ qq606 :)
     have qq608 := HeckeWeil.Money.protectCut _ qq607 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq609 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq4 1) HeckeWeil.Money.DB.onePos qq608
     have qq613 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
       (HeckeWeil.Money.payLeaf 1 1 qq75)
     have qq614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq569) _ qq613
     have qq615 := HeckeWeil.Money.payLeaf 1 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq75) _ qq615
     have qq617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq569) _ qq616
     have qq622 := fun (qq610 : qq569 ≤ qq75) (qq611 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ qq569) => have qq621 := (fun
       (qq612 : qq75 < Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have qq618 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq614 qq617 qq612 :);
       have qq619 := (HeckeWeil.Money.stepTL _ _ _ qq618 (@HeckeWeil.Money.payLe 1 _ _ _ _ qq569 qq617 (@HeckeWeil.Money.payLeft 1 _ _ _ qq569 (HeckeWeil.Money.payLeaf 0 1 qq569)) qq611) :); have qq620 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 1 _ _ _ qq569 qq75 (@HeckeWeil.Money.payLeft 1 _ _ _ qq569 (HeckeWeil.Money.payLeaf 0 1 qq569)) (@HeckeWeil.Money.payRight 1 _ _ _ qq75 (@HeckeWeil.Money.payRight 1 _ _ _ qq75
       (HeckeWeil.Money.payLeaf 1 1 qq75))) qq610) qq619 :); (HeckeWeil.Money.crash _ qq620 :) :); (HeckeWeil.Money.refuteLt _ _ qq621 :)
     have qq623 := HeckeWeil.Money.protectCut _ qq622 qq594 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ qq569 _ qq569 (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq21) (HeckeWeil.Money.NormLemma.rr qq569))
       (@ParamV.y_big u))
     have qq624 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq75) (@Real.exp_pos _) qq623
     have qq633 := fun (qq625 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq626 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq628 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq625 :);
       have qq629 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq626 :); have qq632 := (fun (qq627 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq630 := (HeckeWeil.Money.stepTL _ _ _ qq629
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq627) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq628 qq630) :) :); (HeckeWeil.Money.refuteLe _ _ qq632 :)
     have qq634 := HeckeWeil.Money.protectCut _ qq633 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq635 := HeckeWeil.Money.stepTL _ _ _ qq42 (HeckeWeil.Money.flipEq _ _ qq45)
     have qq636 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq635) qq65
     have qq637 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq635) qq65
     have qq638 := HeckeWeil.Money.DB.logPosLe _ _ qq635 (HeckeWeil.Money.weakenEq _ _ qq45)
     have qq640 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq22)
     have qq641 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq645 := fun (qq1 : ¬(ParamV.g u + ParamV.h u) / ParamV.h u ≤ ParamV.P u) => have qq70 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq69 qq1) :); have qq639 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.stepLT _ _ _ qq66 qq70) :); have qq642 := (HeckeWeil.Money.protectCut _ qq357 (HeckeWeil.Money.protectCut _ qq371) (HeckeWeil.Money.protectCut _ qq540)
       (HeckeWeil.Money.protectCut _ qq564) qq597 qq609 qq624 qq47 qq634 (HeckeWeil.Money.DB.logPosLt _ _ qq636 qq70) qq637 qq638 qq639 (HeckeWeil.Money.DB.rpLog _ _ _ qq40 qq41) (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq640)
       (HeckeWeil.Money.stepLT _ _ _ qq66 qq70) qq567 HeckeWeil.Money.LogConst.upper Real.log_one qq640 (ParamV.g_eq u) (@Real.log_exp _) qq641 (HeckeWeil.Money.DB.powLog qq2 100) (HeckeWeil.Money.NormLemma.rr qq56) (Real.log_inv qq3) :);
       have qq643 := (HeckeWeil.Money.protectCut _ qq62 (HeckeWeil.Money.stepLT _ _ _ qq66 qq70) qq642 :); have qq644 := (HeckeWeil.Money.protectCut _ qq54 (HeckeWeil.Money.relax _ _ qq643) :); (HeckeWeil.Money.badPair _ _ qq48 qq644 :)
     exact Classical.byContradiction qq645)

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, Edge.displ_add_left, bit_law _ _ hn,
    gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.ShaFiniteness.EdgeV
