-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Interface
public import OAI.NumberTheory.ShaFiniteness.Edge.Shift
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
public import OAI.NumberTheory.ShaFiniteness.Flags.Rare

/-!
# Priced rays and approximate gate covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR Ops Real

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

def R := T.phi (fun v => root s.meter p (q v))

def E (e) := T.phi (fun v => point s.meter p (q v) e)

lemma phi_bit : T.phi (fun _ => bit s.meter p) = bit s.meter p := by
  obtain ⟨c,_,hc⟩ := bit_ch s.meter p
  rw [←hc, T.law.diag]

lemma R_eq : R T p q = cadd (E T p q 0) (bit s.meter p) := by
  unfold R E
  simp_rw [fun v => split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _ => base_ch ..) (fun _ => bit_ch ..),
    phi_bit]

lemma base_dist : dist (R T p q) (E T p q 0) = 1 := by
  rw [R_eq, dist_cadd_left, bit_size _ _ s.normalized]

lemma phi_gate (g : Gate) {x y : V → s.X} {a : ℝ}
    (h : ∀ v, dist (s.meter.act g (x v)) (y v) ≤ a) :
    dist (s.meter.act g (T.phi x)) (T.phi y) ≤ a := by
  rw [← T.law.act]
  refine (T.law.lip ..).trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, s.w_sum, one_mul]

set_option maxHeartbeats 4000000 in
lemma translate (i : Vertex u) : ∃ g : Gate,
    dist (s.meter.act g (R T p q)) (R T p q) ≤ 1/u.P^10000 ∧
    ∀ e, dist (s.meter.act g (E T p q e)) (E T p q (e - dir i)) ≤ 1/u.P^10000 := by
  obtain ⟨g, hb, hg⟩ := gate p i
  have hbit : s.meter.act g (bit s.meter p) = bit s.meter p := by
    rw [bit, s.meter.act_f_eq _ p.b.balanced, funext hb]
  have pointwise (v e) : dist (s.meter.act g (point s.meter p (q v) e))
      (point s.meter p (q v) (e - dir i)) ≤ 1/u.P^10000 := by
    rw [point, point, s.meter.act_f_eq _ (p.balanced_tag ..), s.meter.dist_f]
    refine (mul_le_mul_of_nonneg_left (T.tensor.dist_read_le ((p.balanced_tag ..).gate _)
      (p.balanced_tag ..) (hg (q v) e)) u.ratio_pos.le).trans ?_
    rw [s.normalized, ← Param.g]
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq3 := Param.ratio u * (100 * √(1) * Param.g u * √√(1 / Param.P u ^ 59000))
     let qq4 : ℝ := Nat.cast (Param.r u)
     let qq5 := log qq4
     have qq6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000573669247775013928266677027783978593208919654400000 1) _
       (HeckeWeil.Money.payLeaf 0 1685862400000 qq5)
     have qq7 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq6
     let qq8 := qq4 ^ 100
     let qq9 := log qq8
     let qq10 := HeckeWeil.Money.scale 52350464000 qq9
     let qq11 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log 1) + qq10
     let qq12 := qq8 ^ 10000
     let qq13 := HeckeWeil.Money.scale 3549184 (log qq12)
     let qq14 := qq12⁻¹
     let qq15 := HeckeWeil.Money.scale 3549184 (log qq14)
     let qq16 := qq13 + qq15
     let qq17 := qq11 + qq16
     let qq18 := qq8 ^ 59000
     let qq19 := log qq18
     let qq20 := HeckeWeil.Money.scale 887296 qq19
     let qq21 := qq18⁻¹
     let qq22 := log qq21
     let qq23 := HeckeWeil.Money.scale 887296 qq22
     let qq24 := qq20 + qq23
     let qq25 := log √qq21
     let qq26 := HeckeWeil.Money.scale 1774592 qq25
     let qq27 := √√qq21
     let qq28 := log qq27
     let qq29 := qq26 + HeckeWeil.Money.scale 3549184 qq28
     let qq30 := qq24 + qq29
     let qq31 := log qq5
     let qq32 := HeckeWeil.Money.scale 573669247775013928266677027783978593208919656174592 qq31
     let qq33 := HeckeWeil.Money.scale 3549184 (log √(1)) + qq32
     let qq34 := √qq5
     let qq35 := log qq34
     let qq36 := qq34⁻¹
     let qq37 := log qq36
     let qq38 := HeckeWeil.Money.scale 3549184 qq37
     let qq39 := HeckeWeil.Money.scale 3549184 qq35 + qq38
     let qq40 := qq33 + qq39
     let qq41 := qq30 + qq40
     have qq42 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq7)
     let qq43 := √(1) * qq36
     let qq44 := log qq43
     let qq45 := HeckeWeil.Money.scale 3549184 qq44
     let qq46 := Param.g u * qq43
     let qq47 := log qq46
     let qq48 := HeckeWeil.Money.scale 3549184 qq47
     let qq49 := qq45 + qq48
     let qq50 := qq27 * qq46
     let qq51 := log qq50
     let qq52 := HeckeWeil.Money.scale 3549184 qq51
     let qq53 := HeckeWeil.Money.scale 3549184 (log (Param.g u)) + qq52
     let qq54 := qq49 + qq53
     let qq55 := HeckeWeil.Money.NormLemma.qp 99 0 * qq50
     let qq56 := log qq55
     let qq57 := HeckeWeil.Money.scale 3549184 qq56
     let qq58 := qq57 + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq59 : ℝ := Nat.cast u.t
     let qq60 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq59
     let qq61 := log qq60
     let qq62 := HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408 qq61
     let qq63 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq62
     let qq64 := qq54 + (qq58 + qq63)
     let qq65 := HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408 (log qq59)
     let qq66 := HeckeWeil.Money.NormLemma.qp 39999999999 0 * qq5
     let qq67 := log qq66
     let qq68 := qq65 + HeckeWeil.Money.scale 3549184 qq67
     let qq69 := qq68 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let qq70 := qq64 + (qq69 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq71 := HeckeWeil.Money.scale 0 qq5
     let qq72 := HeckeWeil.Money.scale 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000573669247775013928266677027783978593208919654400000 1 + qq71
     let qq73 := qq72 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq74 := HeckeWeil.Money.scale 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000573669247775013928266677027783978593208919654400000 1 + HeckeWeil.Money.scale 1685862400000 qq5
     let qq75 := qq74 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq17 + qq41 + qq70
     have qq76 := HeckeWeil.Money.payScale 16858624000 100 (qq73 + qq17 + qq41 + qq70) qq75 qq5 (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq42)
     have qq77 := HeckeWeil.Money.payRight _ _ _ qq73 _ (@HeckeWeil.Money.payLeft 16858624000 qq11 _ qq16 qq9 (@HeckeWeil.Money.payRight 16858624000 qq10 _ _ qq9 (@HeckeWeil.Money.payLeaf 52350464000 16858624000 qq9)))
     have qq78 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq77)
     have qq79 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq4 100)
     let qq80 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log 1) + HeckeWeil.Money.scale 69209088000 qq9
     have qq81 := HeckeWeil.Money.payRight _ _ _ qq80 _ (@HeckeWeil.Money.payLeft 3549184 _ qq13 qq15 _ (@HeckeWeil.Money.payLeaf 0 3549184 _))
     have qq82 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payRight _ _ _ qq73 _ qq81)
     have qq83 := HeckeWeil.Money.payLeaf 69209088000 35491840000 qq9
     have qq84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log 1)) _ qq83
     let qq85 := HeckeWeil.Money.scale 0 (log qq12) + qq15
     have qq86 := HeckeWeil.Money.payRight _ _ _ qq73 _ (HeckeWeil.Money.payLeft _ _ _ qq85 _ qq84)
     have qq87 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq86)
     let qq88 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log 1) + HeckeWeil.Money.scale 104700928000 qq9
     have qq89 := HeckeWeil.Money.payScale 3549184 10000 (qq73 + (qq80 + qq85) + qq41 + qq70) (qq73 + (qq88 + qq85) + qq41 + qq70) qq9 qq87
     have qq90 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq82) qq89 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.powLog qq8 10000))
     have qq91 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq76 qq78 qq79) qq90
     have qq92 := HeckeWeil.Money.payRight _ _ _ qq88 _ (@HeckeWeil.Money.payLeft 3549184 _ qq13 qq15 _ (@HeckeWeil.Money.payLeaf 0 3549184 _))
     have qq93 := HeckeWeil.Money.payLeft _ _ _ qq41 _ (HeckeWeil.Money.payRight _ _ _ qq73 _ qq92)
     have qq94 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq93)
     have qq95 := HeckeWeil.Money.payRight _ _ _ qq73 _ (@HeckeWeil.Money.payRight 3549184 qq16 _ qq88 _ (@HeckeWeil.Money.payRight 3549184 qq15 _ qq13 _ (@HeckeWeil.Money.payLeaf 3549184 3549184 _)))
     have qq96 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq95)
     have qq97 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq94 qq96 (@HeckeWeil.Money.flipEq _ _ (@log_inv qq12))
     have qq98 := HeckeWeil.Money.payLeaf 52350464000 52350464000 qq9
     have qq99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log 1)) _ qq98
     let qq100 := qq13 + HeckeWeil.Money.scale 7098368 (log qq14)
     have qq101 := HeckeWeil.Money.payRight _ _ _ qq73 _ (HeckeWeil.Money.payLeft _ _ _ qq100 _ qq99)
     have qq102 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq101)
     let qq103 := qq11 + qq100
     let qq104 := qq73 + qq103
     have qq105 := HeckeWeil.Money.payScale 887296 59000 (qq104 + qq41 + qq70) (qq73 + (qq88 + qq100) + qq41 + qq70) qq9 qq102
     have qq106 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (@HeckeWeil.Money.payLeft 887296 qq24 _ qq29 qq19 (@HeckeWeil.Money.payLeft 887296 qq20 _ qq23 qq19 (@HeckeWeil.Money.payLeaf 887296 887296 qq19)))
     have qq107 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq106)
     have qq108 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq105 qq107 (@HeckeWeil.Money.flipEq qq19 _ (@HeckeWeil.Money.DB.powLog qq8 59000))
     have qq109 := HeckeWeil.Money.stepLL _ _ _ qq91 (HeckeWeil.Money.stepLL _ _ _ qq97 qq108)
     let qq110 := HeckeWeil.Money.scale 0 qq22
     have qq111 := HeckeWeil.Money.payRight 887296 qq110 qq23 (HeckeWeil.Money.scale 1774592 qq19) qq22 (HeckeWeil.Money.payLeaf 0 887296 qq22)
     have qq112 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq111)
     have qq113 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq112)
     have qq114 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (HeckeWeil.Money.payLeaf 887296 887296 qq19)
     have qq115 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq114)
     have qq116 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq115)
     have qq117 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq113 (HeckeWeil.Money.payNeg _ _ _ _ qq116) (@HeckeWeil.Money.weakenEq qq22 _ (@log_inv qq18))
     let qq118 := qq20 + qq110
     let qq119 := qq118 + qq29
     have qq120 := HeckeWeil.Money.payRight _ _ _ qq119 _ (@HeckeWeil.Money.payRight 3549184 _ qq39 qq33 qq37 (@HeckeWeil.Money.payRight 3549184 _ qq38 _ qq37 (@HeckeWeil.Money.payLeaf 0 3549184 qq37)))
     have qq121 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq120)
     let qq122 := HeckeWeil.Money.scale 0 qq37
     have qq123 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payLeaf 0 3549184 qq35)
     have qq124 := HeckeWeil.Money.payRight _ _ _ qq119 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq123)
     have qq125 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq124)
     have qq126 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq121 (HeckeWeil.Money.payNeg _ _ _ _ qq125) (HeckeWeil.Money.weakenEq _ _ (log_inv qq34))
     have qq127 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919654400000 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq127)
     let qq129 := HeckeWeil.Money.scale 0 qq35
     let qq130 := qq129 + qq122
     let qq131 := qq33 + qq130
     let qq132 := qq119 + qq131
     have qq133 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payLeft _ _ _ qq103 _ qq128)
     let qq134 := HeckeWeil.Money.scale 573669247775013928266677027783978593208919654400000 1 + qq71
     let qq135 := qq134 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq136 := qq135 + qq103 + qq132
     let qq137 := qq136 + qq70
     have qq138 := HeckeWeil.Money.payScale 573669247775013928266677027783978593208919652625408 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq137 (qq104 + qq132 + qq70) 1
       (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq133)
     have qq139 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919652625408 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq139
     have qq141 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq140)
     have qq142 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq141)
     have qq143 := HeckeWeil.Money.payScale 573669247775013928266677027783978593208919652625408 1 qq137 (qq134 + (HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq103 + qq132 + qq70) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq142
     have qq144 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq138 qq143 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq145 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919652625408 573669247775013928266677027783978593208919652625408 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0))) _ qq145
     have qq147 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq146)
     have qq148 := HeckeWeil.Money.payRight _ _ _ qq136 _ (HeckeWeil.Money.payRight _ _ _ qq64 _ qq147)
     have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq142 qq148 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have qq150 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq117 qq126) (HeckeWeil.Money.stepLL _ _ _ qq144 qq149)
     have qq151 := HeckeWeil.Money.payRight _ _ _ qq135 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919640203264 qq11 _ qq100 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919640203264 _ _ qq10 _
       (@HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 573669247775013928266677027783978593208919640203264 _)))
     have qq152 := HeckeWeil.Money.payLeft _ _ _ (qq64 + (qq68 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq151)
     have qq153 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 573669247775013928266677027783978593208919640203264 _) qq152 (HeckeWeil.Money.flipEq _ _ log_one)
     have qq154 := HeckeWeil.Money.payLeaf 0 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0))
     have qq155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq154
     have qq156 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq155)
     let qq157 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195728419310 (log 1) + qq10 + qq100
     let qq158 := qq135 + qq157 + qq132
     have qq159 := HeckeWeil.Money.payRight _ _ _ qq158 _ (HeckeWeil.Money.payRight _ _ _ qq64 _ qq156)
     have qq160 := HeckeWeil.Money.payLeaf 3549184 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have qq161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq160
     have qq162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq161
     let qq163 := qq68 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     have qq164 := HeckeWeil.Money.payRight _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq162)
     let qq165 := qq64 + (qq163 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq166 := qq64 + (qq163 + (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 21295104 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq167 := qq158 + qq166
     have qq168 := HeckeWeil.Money.payScale 3549184 1 (qq158 + qq165) qq167 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) (HeckeWeil.Money.payRight _ _ _ qq158 _ qq164)
     have qq169 := HeckeWeil.Money.payLeaf 3549184 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))
     have qq170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ qq169
     have qq171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21295104 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq170
     have qq172 := HeckeWeil.Money.payRight _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq171)
     have qq173 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq168 (HeckeWeil.Money.payRight _ _ _ qq158 _ qq172)
     have qq174 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq159 qq173 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 39999999999 9765624 1 4095 rfl))
     have qq175 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000 42590208 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq175
     have qq177 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq176)
     have qq178 := HeckeWeil.Money.payLeft _ _ _ qq166 _ (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq177)
     let qq179 := qq134 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992042590208
       (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq180 := HeckeWeil.Money.payScale 3549184 12 qq167 (qq179 + qq157 + qq132 + qq166) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq178
     have qq181 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195728419310 3549184 (log 1)
     have qq182 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeft _ _ _ qq10 _ qq181)
     have qq183 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq179 _ qq182)
     have qq184 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq180 (HeckeWeil.Money.payLeft _ _ _ qq166 _ qq183)
     have qq185 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq158 _ qq172) qq184 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 4095 1 12 0 rfl))
     have qq186 := HeckeWeil.Money.payLeaf 21295104 17745920 (log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq186
     have qq188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq187
     have qq189 := HeckeWeil.Money.payRight _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq188)
     let qq190 := qq179 + (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195731968494 (log 1) + qq10 + qq100) + qq132
     let qq191 := qq163 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 39041024 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq192 := qq64 + qq191
     have qq193 := HeckeWeil.Money.payScale 3549184 5 (qq190 + qq165) (qq190 + qq192) (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq190 _ qq189)
     have qq194 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195731968494 3549184 (log 1)
     have qq195 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeft _ _ _ qq10 _ qq194)
     have qq196 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq179 _ qq195)
     have qq197 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq193 (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq196)
     have qq198 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184 qq165 qq166 _ _ qq164) qq197 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 9765624 24 5 0 rfl))
     have qq199 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq153 qq174) (HeckeWeil.Money.stepLL _ _ _ qq185 qq198)
     have qq200 := HeckeWeil.Money.payRight _ _ _ qq54 _ (@HeckeWeil.Money.payLeft 3549184 _ qq58 qq63 _ (@HeckeWeil.Money.payRight 3549184 _ _ qq57 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
     let qq201 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195735517678 (log 1) + qq10 + qq100
     let qq202 := qq179 + qq201 + qq132
     have qq203 := HeckeWeil.Money.payRight _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq191 _ qq200)
     have qq204 := HeckeWeil.Money.payLeaf 39041024 3549184 (log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq204
     have qq206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq205
     let qq207 := qq54 + (qq57 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq63)
     have qq208 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq206)
     let qq209 := qq163 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq210 := qq207 + qq209
     let qq211 := qq202 + qq210
     have qq212 := HeckeWeil.Money.payScale 3549184 1 (qq202 + (qq207 + qq191)) qq211 (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq202 _ qq208)
     have qq213 := HeckeWeil.Money.payLeaf 3549184 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42590208 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq213
     have qq215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq214
     have qq216 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq215)
     have qq217 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq212 (HeckeWeil.Money.payRight _ _ _ qq202 _ qq216)
     have qq218 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq203 qq217 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have qq219 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992042590208 7098368 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq219
     have qq221 := HeckeWeil.Money.payLeft _ _ _ qq201 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq220)
     have qq222 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payLeft _ _ _ qq132 _ qq221)
     let qq223 := qq134 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992049688576
       (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq224 := HeckeWeil.Money.payScale 3549184 2 qq211 (qq223 + qq201 + qq132 + qq210) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq222
     have qq225 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195735517678 3549184 (log 1)
     have qq226 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeft _ _ _ qq10 _ qq225)
     have qq227 := HeckeWeil.Money.payLeft _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq226)
     have qq228 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq224 (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq227)
     have qq229 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq216) qq228 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have qq230 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (@HeckeWeil.Money.payRight 3549184 _ qq29 qq118 qq28 (@HeckeWeil.Money.payRight 3549184 _ _ qq26 qq28 (@HeckeWeil.Money.payLeaf 0 3549184 qq28)))
     let qq231 := qq223 + (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195739066862 (log 1) + qq10 + qq100)
     have qq232 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq230)
     let qq233 := HeckeWeil.Money.scale 0 qq28
     let qq234 := qq26 + qq233
     let qq235 := qq118 + qq234
     have qq236 := HeckeWeil.Money.payScale 1774592 2 (qq231 + (qq235 + qq131) + qq210) (qq231 + qq132 + qq210) qq28 qq232
     have qq237 := HeckeWeil.Money.payLeft _ _ _ qq131 _ (@HeckeWeil.Money.payRight 1774592 qq234 _ qq118 qq25 (@HeckeWeil.Money.payLeft 1774592 qq26 _ qq233 qq25 (@HeckeWeil.Money.payLeaf 1774592 1774592 qq25)))
     have qq238 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq237)
     have qq239 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq236 qq238 (@HeckeWeil.Money.weakenEq _ qq25 (@HeckeWeil.Money.DB.sqrtLog _ (@sqrt_nonneg qq21)))
     let qq240 := qq118 + (HeckeWeil.Money.scale 3549184 qq25 + qq233)
     have qq241 := HeckeWeil.Money.payRight _ _ _ qq240 _ (@HeckeWeil.Money.payLeft 3549184 _ qq33 qq130 _ (@HeckeWeil.Money.payLeft 3549184 _ _ qq32 _ (@HeckeWeil.Money.payLeaf 0 3549184 _)))
     have qq242 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq241)
     let qq243 := HeckeWeil.Money.scale 0 (log √(1)) + qq32 + qq130
     let qq244 := qq240 + qq243
     have qq245 := HeckeWeil.Money.payScale 1774592 2 (qq231 + qq244 + qq210) (qq231 + (qq240 + qq131) + qq210) (log √(1)) qq242
     have qq246 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195739066862 1774592 (log 1)
     have qq247 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeft _ _ _ qq10 _ qq246)
     have qq248 := HeckeWeil.Money.payLeft _ _ _ qq244 _ (HeckeWeil.Money.payRight _ _ _ qq223 _ qq247)
     have qq249 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
     have qq250 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq249)
     have qq251 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq245 (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq248) qq250
     have qq252 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq218 qq229) (HeckeWeil.Money.stepLL _ _ _ qq239 qq251)
     have qq253 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq109 qq150) (HeckeWeil.Money.stepLL _ _ _ qq199 qq252)
     have qq254 := HeckeWeil.Money.payLeft _ _ _ qq243 _ (@HeckeWeil.Money.payRight 1774592 qq234 _ qq118 qq25 (@HeckeWeil.Money.payLeft 1774592 qq26 _ qq233 qq25 (@HeckeWeil.Money.payLeaf 1774592 1774592 qq25)))
     let qq255 := HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195740841454 (log 1) + qq10
     let qq256 := qq255 + qq100
     let qq257 := qq223 + qq256
     have qq258 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq254)
     have qq259 := HeckeWeil.Money.payScale 887296 2 (qq257 + (qq235 + qq243) + qq210) (qq257 + qq244 + qq210) qq25 qq258
     have qq260 := HeckeWeil.Money.payRight _ _ _ qq257 _ (@HeckeWeil.Money.payLeft 887296 qq235 _ qq243 qq22 (@HeckeWeil.Money.payLeft 887296 qq118 qq24 qq234 qq22 (@HeckeWeil.Money.payRight 887296 qq110 qq23 qq20 qq22
       (HeckeWeil.Money.payLeaf 0 887296 qq22))))
     have qq261 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq18) (HeckeWeil.Money.DB.evenNN qq8 29500)
     have qq262 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq261)
     have qq263 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq259 (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq260) qq262
     have qq264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3549184 qq56)
     have qq265 := HeckeWeil.Money.payRight _ _ _ qq54 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq264)
     let qq266 := qq257 + (qq24 + qq234 + qq243)
     have qq267 := HeckeWeil.Money.payRight _ _ _ qq266 _ (HeckeWeil.Money.payLeft _ _ _ qq209 _ qq265)
     have qq268 := HeckeWeil.Money.payLeaf 0 3549184 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq269 := HeckeWeil.Money.scale 0 qq56
     have qq270 := HeckeWeil.Money.payLeft _ _ _ qq63 _ (HeckeWeil.Money.payRight _ _ _ qq269 _ qq268)
     have qq271 := HeckeWeil.Money.payLeft _ _ _ qq209 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq270)
     have qq272 := HeckeWeil.Money.payRight 3549184 qq52 (HeckeWeil.Money.scale 7098368 qq51) (HeckeWeil.Money.scale 3549184 (log (Param.g u))) qq51 (HeckeWeil.Money.payLeaf 3549184 3549184 qq51)
     let qq273 := qq269 + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq274 := qq273 + qq63
     have qq275 := HeckeWeil.Money.payLeft _ _ _ qq274 _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq272)
     have qq276 := HeckeWeil.Money.payRight _ _ _ qq266 _ (HeckeWeil.Money.payLeft _ _ _ qq209 _ qq275)
     have qq277 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq266 _ qq271) qq276
     have qq278 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq12) (HeckeWeil.Money.DB.evenNN qq8 5000)
     have qq279 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.rr (√(1)))
     have qq280 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq279 (HeckeWeil.Money.NormLemma.rr (Param.g u))
     have qq281 := HeckeWeil.Money.NormLemma.tr _ _ _ qq280 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm _ _)))
     have qq282 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ 59000)
     have qq283 := HeckeWeil.Money.Translate.rpowN (Param.P u) 59000
     have qq284 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq285 := HeckeWeil.Money.NormLemma.tr _ _ _ qq284 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
     have qq286 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq285
     have qq287 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq286 (HeckeWeil.Money.NormLemma.qp_nat 58999)
     have qq288 := HeckeWeil.Money.NormLemma.tr _ _ _ qq287 (HeckeWeil.Money.NormLemma.rpnat qq8 58999)
     have qq289 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 59000)))) _ qq283 qq288
     have qq290 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq289)
     have qq291 := HeckeWeil.Money.NormLemma.tr _ _ _ qq290 (HeckeWeil.Money.NormLemma.ti1' qq21)
     have qq292 := HeckeWeil.Money.NormLemma.co sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq282 qq291)
     have qq293 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq281 (HeckeWeil.Money.NormLemma.co sqrt _ _ qq292)
     have qq294 := HeckeWeil.Money.NormLemma.tr _ _ _ qq293 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq27) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm _ qq27)))
     have qq295 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq36) qq294
     have qq296 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
     have qq297 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq296 (@HeckeWeil.Money.NormLemma.tr _ _ qq50 (@HeckeWeil.Money.NormLemma.tiass qq27 _ qq36) (@HeckeWeil.Money.NormLemma.co₂ _ qq27 qq27 _ qq46
       (@HeckeWeil.Money.NormLemma.rr qq27) (@HeckeWeil.Money.NormLemma.tiass _ _ qq36)))
     have qq298 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq36) qq297
     have qq299 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq36 _) qq298
     have qq300 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ 10000)
     have qq301 := HeckeWeil.Money.Translate.rpowN (Param.P u) 10000
     have qq302 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ qq301 (@HeckeWeil.Money.NormLemma.tr _ _ qq12
       (@HeckeWeil.Money.NormLemma.co₂ _ _ qq8 _ _ qq286 (@HeckeWeil.Money.NormLemma.qp_nat 9999)) (@HeckeWeil.Money.NormLemma.rpnat qq8 9999))
     have qq303 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq302)
     have qq304 := HeckeWeil.Money.NormLemma.tr _ _ _ qq303 (HeckeWeil.Money.NormLemma.ti1' qq14)
     have qq305 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq295 qq299) (HeckeWeil.Money.NormLemma.tr _ _ _ qq300 qq304)
     have qq309 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 3549184 qq233 _ qq26 qq28 (@HeckeWeil.Money.payLeaf 0 3549184 qq28))
     have qq310 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payLeft _ _ _ qq243 _ qq309)
     have qq311 := HeckeWeil.Money.payLeft _ _ _ (qq54 + qq274 + qq209) _ qq310
     have qq312 := HeckeWeil.Money.payRight 3549184 qq48 (HeckeWeil.Money.scale 7098368 qq47) qq45 qq47 (HeckeWeil.Money.payLeaf 3549184 3549184 qq47)
     have qq313 := HeckeWeil.Money.payLeft _ _ _ qq274 _ (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq312)
     let qq314 := qq257 + (qq30 + qq243)
     have qq315 := HeckeWeil.Money.payRight _ _ _ qq314 _ (HeckeWeil.Money.payLeft _ _ _ qq209 _ qq313)
     have qq320 := fun (qq316 : 0 < qq55) => have qq319 := (fun (qq317 : qq50 ≤ 0) => have qq318 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq50) qq317 :); (HeckeWeil.Money.absurdLe _ _ qq318 qq316 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq319 :)
     have qq324 := HeckeWeil.Money.payLeaf 3549184 3549184 (log (Param.g u))
     have qq325 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq324)
     have qq326 := HeckeWeil.Money.payLeft _ _ _ qq209 _ (HeckeWeil.Money.payLeft _ _ _ qq274 _ qq325)
     let qq327 := HeckeWeil.Money.scale 7098368 (log (Param.g u)) + qq52
     have qq328 := HeckeWeil.Money.payLeft _ _ _ qq327 _ (@HeckeWeil.Money.payLeft 3549184 qq45 _ qq48 qq44 (@HeckeWeil.Money.payLeaf 3549184 3549184 qq44))
     have qq329 := HeckeWeil.Money.payLeft _ _ _ qq209 _ (HeckeWeil.Money.payLeft _ _ _ qq274 _ qq328)
     have qq330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq314 _ qq326) (HeckeWeil.Money.payRight _ _ _ qq314 _ qq329)
     have qq336 := fun (qq331 : 0 < qq50) (qq332 : 0 ≤ qq27) => have qq335 := (fun (qq333 : qq46 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq332 qq333) qq331 :); (HeckeWeil.Money.refuteLe _ _ qq335 :)
     have qq341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (@HeckeWeil.Money.payRight 3549184 _ _ qq65 qq67 (@HeckeWeil.Money.payLeaf 0 3549184 qq67))
     have qq342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq341
     let qq343 := HeckeWeil.Money.scale 7098368 qq44 + qq48 + qq327 + qq274
     have qq344 := HeckeWeil.Money.payRight _ _ _ qq314 _ (HeckeWeil.Money.payRight _ _ _ qq343 _ qq342)
     let qq345 := HeckeWeil.Money.scale 0 qq67
     let qq346 := qq65 + qq345
     have qq347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ qq346 _ qq155)
     have qq348 := HeckeWeil.Money.payRight _ _ _ qq314 _ (HeckeWeil.Money.payRight _ _ _ qq343 _ qq347)
     have qq349 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919656174592 3549184 qq31
     have qq350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log √(1))) _ qq349
     have qq351 := HeckeWeil.Money.payRight _ _ _ qq30 _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq350)
     let qq352 := qq346 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq353 := HeckeWeil.Money.payLeft _ _ _ (qq343 + qq352) _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq351)
     have qq359 := fun (qq354 : 0 < qq46) (qq355 : 0 ≤ qq43) => have qq358 := (fun (qq356 : Param.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq356 qq355) qq354 :); (HeckeWeil.Money.refuteLe _ _ qq358 :)
     have qq360 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq34) (sqrt_nonneg qq5)
     have qq361 := HeckeWeil.Money.DB.mulNN _ _ (sqrt_nonneg 1) qq360
     have qq362 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
     have qq363 := HeckeWeil.Money.NormLemma.qp_mul 199 0 199999999 0 39999999999 0 rfl
     have qq364 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq362 qq363) (HeckeWeil.Money.NormLemma.rr qq5)
     have qq365 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
     have qq366 := HeckeWeil.Money.Translate.r_eq _ (200 * Nat.cast Param.B * Param.h u) _ _ (HeckeWeil.Money.NormLemma.rr (Param.g u)) qq364
     have qq367 := HeckeWeil.Money.Translate.yes _ _ qq366 (Param.g_eq u)
     let qq371 := HeckeWeil.Money.scale 573669247775013928266677027783978593208919659723776 qq31
     have qq372 := HeckeWeil.Money.payLeft _ _ _ qq371 _ (HeckeWeil.Money.payLeaf 0 3549184 (log √(1)))
     have qq373 := HeckeWeil.Money.payRight _ _ _ qq30 _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq372)
     let qq374 := qq49 + qq327
     let qq375 := qq374 + qq274
     let qq376 := qq375 + qq352
     have qq377 := HeckeWeil.Money.payLeft _ _ _ qq376 _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq373)
     have qq378 := HeckeWeil.Money.payRight _ _ _ qq129 _ (HeckeWeil.Money.payLeaf 0 3549184 qq37)
     let qq379 := qq129 + qq38
     have qq380 := HeckeWeil.Money.payRight 3549184 qq130 qq379 (HeckeWeil.Money.scale 3549184 (log √(1)) + qq371) qq37 qq378
     have qq381 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq380)
     have qq382 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq377 (HeckeWeil.Money.payLeft _ _ _ qq376 _ qq381)
     have qq388 := fun (qq383 : 0 < qq46) (qq384 : 0 ≤ Param.g u) => have qq387 := (fun (qq385 : qq43 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq384 qq385) qq383 :); (HeckeWeil.Money.refuteLe _ _ qq387 :)
     have qq392 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919657949184 1774592 qq31
     have qq393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log √(1))) _ qq392
     have qq394 := HeckeWeil.Money.payRight _ _ _ qq30 _ (HeckeWeil.Money.payLeft _ _ _ qq379 _ qq393)
     have qq395 := HeckeWeil.Money.payLeft _ _ _ qq376 _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq394)
     let qq396 := HeckeWeil.Money.scale 3549184 (log √(1)) + HeckeWeil.Money.scale 573669247775013928266677027783978593208919657949184 qq31
     have qq397 := HeckeWeil.Money.payRight _ _ _ qq396 _ (@HeckeWeil.Money.payLeft 3549184 qq129 _ qq38 qq35 (HeckeWeil.Money.payLeaf 0 3549184 qq35))
     have qq398 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq397)
     let qq399 := qq30 + (qq396 + qq39)
     let qq400 := qq257 + qq399
     have qq401 := HeckeWeil.Money.payScale 1774592 2 (qq257 + (qq30 + (qq396 + qq379)) + qq376) (qq400 + qq376) qq35 (HeckeWeil.Money.payLeft _ _ _ qq376 _ qq398)
     have qq406 := fun (qq402 : 0 ≤ qq66) => have qq405 := (fun (qq403 : qq5 < 0) => have qq404 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq5) qq403 :); (HeckeWeil.Money.absurdLt _ _ qq404 qq402 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq405 :)
     have qq410 := HeckeWeil.Money.payRight _ _ _ qq374 _ (@HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 _ qq63 qq273 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919652625408 _ _ qq62 _
       (@HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 573669247775013928266677027783978593208919652625408 _)))
     let qq411 := HeckeWeil.Money.scale 0 (log qq59) + qq345 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log
       (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq412 := HeckeWeil.Money.payRight _ _ _ qq400 _ (HeckeWeil.Money.payLeft _ _ _ qq411 _ qq410)
     have qq413 := HeckeWeil.Money.payLeaf 0 573669247775013928266677027783978593208919652625408 (log qq59)
     have qq414 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq345 _ qq413)
     have qq415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq414
     have qq416 := HeckeWeil.Money.payRight _ _ _ qq400 _ (HeckeWeil.Money.payRight _ _ _ qq375 _ qq415)
     have qq417 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919652625408 573669247775013928266677027783978593208919652625408 qq61
     let qq418 := HeckeWeil.Money.scale 1147338495550027856533354055567957186417839305250816 qq61
     have qq419 := HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 qq62 qq418
       (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq61 qq417
     have qq420 := HeckeWeil.Money.payRight _ _ _ qq374 _ (HeckeWeil.Money.payRight _ _ _ qq273 _ qq419)
     have qq421 := HeckeWeil.Money.payRight _ _ _ qq400 _ (HeckeWeil.Money.payLeft _ _ _ qq411 _ qq420)
     let qq423 := HeckeWeil.Money.scale 1 qq66
     let qq426 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq59)
     let qq430 := HeckeWeil.Money.scale 40000000000 qq5 + HeckeWeil.Money.scale 1 (Param.g u)
     let qq431 := HeckeWeil.Money.scale 40000000000 qq60 + HeckeWeil.Money.scale 40000000000 qq426
     let qq432 := HeckeWeil.Money.scale 0 qq66 + qq431
     let qq433 := qq430 + qq432
     have qq434 := HeckeWeil.Money.payScale 1 1 qq433 (qq430 + (qq423 + qq431)) qq66 (@HeckeWeil.Money.payRight 1 _ _ _ qq66 (@HeckeWeil.Money.payLeft 1 _ qq423 _ qq66 (@HeckeWeil.Money.payLeaf 0 1 qq66)))
     let qq435 := HeckeWeil.Money.scale 80000000000 qq5
     let qq436 := qq435 + HeckeWeil.Money.scale 1 (Param.g u)
     have qq437 := HeckeWeil.Money.payScale 1 40000000000 qq433 (qq436 + qq432) qq5 (@HeckeWeil.Money.payLeft 40000000000 qq430 _ qq432 qq5 (@HeckeWeil.Money.payLeft 40000000000 _ _ _ qq5
       (@HeckeWeil.Money.payLeaf 40000000000 40000000000 qq5)))
     let qq440 := qq435 + HeckeWeil.Money.scale 0 (Param.g u)
     have qq441 := HeckeWeil.Money.payRight _ _ _ qq440 _ (@HeckeWeil.Money.payRight 40000000000 _ qq431 qq423 qq426 (@HeckeWeil.Money.payRight 40000000000 _ _ _ qq426 (@HeckeWeil.Money.payLeaf 0 40000000000 qq426)))
     have qq442 := HeckeWeil.Money.payLeaf 40000000000 40000000000 qq60
     let qq443 := HeckeWeil.Money.scale 0 qq426
     have qq444 := HeckeWeil.Money.payRight _ _ _ qq423 _ (HeckeWeil.Money.payLeft _ _ _ qq443 _ qq442)
     let qq447 := qq423 + (HeckeWeil.Money.scale 80000000000 qq60 + qq443)
     have qq448 := HeckeWeil.Money.payRight _ _ _ qq435 _ (HeckeWeil.Money.payLeaf 0 1 (Param.g u))
     have qq450 := HeckeWeil.Money.payRight _ _ _ qq430 _ (@HeckeWeil.Money.payRight 40000000000 _ qq431 qq423 qq426 (@HeckeWeil.Money.payRight 40000000000 qq443 _ _ qq426 (@HeckeWeil.Money.payLeaf 0 40000000000 qq426)))
     have qq455 := fun (qq422 : qq423 = HeckeWeil.Money.scale 40000000000 qq5) (qq424 : Param.g u = qq66) (qq425 : qq426 = qq60) (qq427 : 0 < Param.g u) (qq428 : qq5 ≤ qq426) => have qq438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq434 qq437
       (HeckeWeil.Money.weakenEq _ _ qq422) :); have qq439 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ qq436 qq432 _ (@HeckeWeil.Money.payRight 1 _ _ qq435 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
       (@HeckeWeil.Money.payRight 1 qq432 _ _ qq66 (@HeckeWeil.Money.payLeft 1 _ qq423 qq431 qq66 (@HeckeWeil.Money.payLeaf 0 1 qq66))) (HeckeWeil.Money.weakenEq _ _ qq424) :); have qq445 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq441
       (HeckeWeil.Money.payRight _ _ _ qq440 _ qq444) (HeckeWeil.Money.weakenEq _ _ qq425) :); have qq446 := (HeckeWeil.Money.stepLL _ _ _ qq438 (HeckeWeil.Money.stepLL _ _ _ qq439 qq445) :); have qq449 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payZero 1 (qq440 + qq447)) (HeckeWeil.Money.payLeft _ _ _ qq447 _ qq448) qq427 :); have qq451 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40000000000 qq430 qq436 _ qq5
       (@HeckeWeil.Money.payLeft 40000000000 _ qq435 _ qq5 (@HeckeWeil.Money.payLeaf 40000000000 40000000000 qq5))) qq450 qq428 :); have qq454 := (fun (qq429 : qq60 ≤ 0) => have qq452 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 40000000000 _ _ _ qq60 _ (@HeckeWeil.Money.payRight 40000000000 _ qq447 qq436 qq60 qq444) (@HeckeWeil.Money.payZero 40000000000 _) qq429) qq451 :); have qq453 := (HeckeWeil.Money.stepLT _ _ _ qq446
       (HeckeWeil.Money.stepTL _ _ _ qq449 qq452) :); (HeckeWeil.Money.crash _ qq453 :) :); (HeckeWeil.Money.refuteLe _ _ qq454 :)
     have qq456 := HeckeWeil.Money.NormLemma.ticomm qq59 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq457 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq458 := HeckeWeil.Money.DB.rpPos _ qq59 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq459 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq59)
     have qq460 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq459
     have qq461 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq460
     have qq462 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq461
     have qq463 := HeckeWeil.Money.Translate.yes _ _ qq462 (Param.r_eq u)
     have qq464 := HeckeWeil.Money.stepTL _ _ _ qq458 (HeckeWeil.Money.flipEq _ _ qq463)
     have qq465 := HeckeWeil.Money.DB.logPosLe _ _ qq464 (HeckeWeil.Money.weakenEq _ _ qq463)
     have qq470 := HeckeWeil.Money.payLeaf 49688576 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260992000000000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq471 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq470
     have qq472 := HeckeWeil.Money.payLeft _ _ _ qq256 _ (HeckeWeil.Money.payRight _ _ _ qq134 _ qq471)
     let qq473 := qq273 + (HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 (log (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + qq418)
     let qq474 := qq374 + qq473
     let qq475 := qq474 + qq411
     have qq476 := HeckeWeil.Money.payLeft _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq399 _ qq472)
     let qq477 := qq134 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 49688576 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq256 + qq399 + qq475
     have qq478 := HeckeWeil.Money.payScale 827566716351722343142927045274060290260991997440000000000000000000000000000000000000000000000000000082756671635172234314292704527406029026099200000 10000 qq477 (qq400 + qq475) (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) qq476
     have qq479 := HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919654400000 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000573669247775013928266677027783978593208919654400000 1
     have qq480 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 49688576 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq479)
     have qq481 := HeckeWeil.Money.payLeft _ _ _ qq399 _ (HeckeWeil.Money.payLeft _ _ _ qq256 _ qq480)
     let qq482 := HeckeWeil.Money.scale 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000001147338495550027856533354055567957186417839308800000 1 + qq71
     let qq483 := qq482 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 49688576 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq484 := qq483 + qq256 + qq399
     have qq485 := HeckeWeil.Money.payScale 827566716351722343142927045274060290260991997440000000000000000000000000000000000000000000000000000082756671635172234314292704527406029026099200000 6932 qq477 (qq484 + qq475) 1
       (HeckeWeil.Money.payLeft _ _ _ qq475 _ qq481)
     have qq486 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq478 qq485 HeckeWeil.Money.LogConst.upper
     have qq487 := HeckeWeil.Money.payRight _ _ _ qq484 _ (@HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 _ qq411 qq474 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919652625408 _ _ _ _
       (@HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 _ _ _ _ qq146)))
     have qq488 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq345 _ qq413)
     have qq489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq488
     have qq490 := HeckeWeil.Money.payRight _ _ _ qq484 _ (HeckeWeil.Money.payRight _ _ _ qq474 _ qq489)
     have qq491 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq492 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq493 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq492
     have qq494 := HeckeWeil.Money.NormLemma.tr _ _ _ qq493 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq495 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq494
     have qq496 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq495) (HeckeWeil.Money.NormLemma.rr qq59)
     have qq497 := HeckeWeil.Money.Translate.yes _ _ qq496 (Param.t_big u)
     have qq498 := HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) qq497
     have qq499 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq487 qq490 qq498
     have qq500 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 39999999999 0)) + HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (@HeckeWeil.Money.payRight 3549184 qq345 _ qq65 qq67
       (@HeckeWeil.Money.payLeaf 0 3549184 qq67))
     have qq501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208
       (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq500
     let qq502 := qq54 + qq473
     have qq503 := HeckeWeil.Money.payRight _ _ _ qq484 _ (HeckeWeil.Money.payRight _ _ _ qq502 _ qq501)
     have qq506 := HeckeWeil.Money.payRight _ _ _ qq483 _ (@HeckeWeil.Money.payRight 3549184 qq16 qq100 qq255 _ (@HeckeWeil.Money.payRight 3549184 qq15 _ qq13 _ (@HeckeWeil.Money.payLeaf 3549184 3549184 _)))
     let qq507 := qq69 + (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0)) + (HeckeWeil.Money.scale 42590208 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq508 := HeckeWeil.Money.payLeft _ _ _ (qq502 + qq507) _ (HeckeWeil.Money.payLeft _ _ _ qq399 _ qq506)
     have qq509 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (@HeckeWeil.Money.payRight 3549184 qq473 _ qq54 qq56 (@HeckeWeil.Money.payLeft 3549184 qq273 qq58 _ qq56 (@HeckeWeil.Money.payLeft 3549184 qq269 qq57 _ qq56
       (HeckeWeil.Money.payLeaf 0 3549184 qq56))))
     let qq510 := qq483 + (qq255 + qq16) + qq399
     have qq511 := HeckeWeil.Money.DB.evenPos _ 10000 (HeckeWeil.Money.DB.evenPos _ 100 qq464)
     have qq512 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq12) qq511
     have qq515 := HeckeWeil.Money.payLeaf 0 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 (log (log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq516 := HeckeWeil.Money.payRight _ _ _ qq58 _ (HeckeWeil.Money.payLeft _ _ _ qq418 _ qq515)
     have qq517 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq516)
     have qq518 := HeckeWeil.Money.payRight _ _ _ qq483 _
       (@HeckeWeil.Money.payLeft 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 qq255 _ qq16 _
       (@HeckeWeil.Money.payLeft 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 _ _ qq10 _
       (@HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927971572248924953453274944516708778952728195740841454 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999926824233753374925596741590461140821766310356435590638 _)))
     let qq519 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq418
     have qq520 := HeckeWeil.Money.payLeft _ _ _ (qq54 + (qq58 + qq519) + qq507) _ (HeckeWeil.Money.payLeft _ _ _ qq399 _ qq518)
     have qq521 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq527 := fun (qq522 : 0 < qq60) (qq523 : 0 ≤ qq59) => have qq526 := (fun (qq524 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq524 qq523) qq522 :);
       (HeckeWeil.Money.refuteLe _ _ qq526 :)
     have qq528 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq59)
     have qq537 := fun (qq529 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq530 : HeckeWeil.Money.scale 10000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq532 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq529 :);
       have qq533 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq530 :); have qq536 := (fun (qq531 : 1 ≤ log (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq534 := (HeckeWeil.Money.stepTL _ _ _ qq533
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq531) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq532 qq534) :) :); (HeckeWeil.Money.refuteLe _ _ qq536 :)
     have qq538 := HeckeWeil.Money.protectCut _ qq537 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq417
     let qq542 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq62
     have qq543 := HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 qq542 qq519 qq58 qq61 qq541
     have qq544 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq543)
     let qq545 := qq483 + (HeckeWeil.Money.scale 16551334327034446862858540905481205805219839948799999999999999999999999999999999999999999999999999854795806002299879050016534977849600719038552176432092 (log 1) + qq10 + qq16)
     have qq546 := HeckeWeil.Money.payRight _ _ _ (qq545 + qq399) _ qq544
     have qq547 := HeckeWeil.Money.payRight _ _ _ qq30 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919652625408 qq396 _ qq39 qq31
       (@HeckeWeil.Money.payRight 573669247775013928266677027783978593208919652625408 _ _ _ qq31 (@HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919657949184 573669247775013928266677027783978593208919652625408 qq31)))
     let qq548 := qq54 + (qq58 + qq542) + qq507
     have qq549 := HeckeWeil.Money.payLeft _ _ _ qq548 _ (HeckeWeil.Money.payRight _ _ _ qq545 _ qq547)
     have qq553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq426) _ (HeckeWeil.Money.payLeaf 0 1 qq60)
     have qq554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq553
     have qq555 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq60) _ (HeckeWeil.Money.payLeaf 1 1 qq426)
     have qq556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq555
     have qq561 := fun (qq550 : qq426 = qq60) (qq551 : qq426 ≤ qq5) => have qq557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq554 qq556 (HeckeWeil.Money.flipEq _ _ qq550) :); have qq560 := (fun (qq552 : qq5 < qq60) =>
       have qq558 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq426 qq5 qq556 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq551) (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq60
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq554 qq552) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq557 qq558) :) :); (HeckeWeil.Money.refuteLt _ _ qq560 :)
     have qq562 := HeckeWeil.Money.DB.logPosLe _ _ qq458 (HeckeWeil.Money.flipEq _ _ qq463)
     have qq563 := HeckeWeil.Money.protectCut _ qq561 (HeckeWeil.Money.DB.rpLog _ _ _ qq456 qq457) qq562
     have qq566 := HeckeWeil.Money.payRight _ _ _ qq483 _
       (@HeckeWeil.Money.payLeft 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 qq11 _ qq16 _
       (@HeckeWeil.Money.payLeft 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 _ _ qq10 _
       (@HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 _)))
     let qq567 := qq30 + (HeckeWeil.Money.scale 3549184 (log √(1)) + HeckeWeil.Money.scale 1147338495550027856533354055567957186417839310574592 qq31 + qq39)
     have qq568 := HeckeWeil.Money.payLeft _ _ _ qq548 _ (HeckeWeil.Money.payLeft _ _ _ qq567 _ qq566)
     have qq569 := HeckeWeil.Money.payLeaf 49688576 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq570 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq569
     have qq571 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payRight _ _ _ qq482 _ qq570)
     have qq572 := HeckeWeil.Money.payLeft _ _ _ qq548 _ (HeckeWeil.Money.payLeft _ _ _ qq567 _ qq571)
     let qq573 := qq482 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276137904622
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq17 + qq567
     have qq574 := HeckeWeil.Money.payScale 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 1 (qq483 + qq17 + qq567 + qq548)
       (qq573 + qq548) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq572
     have qq575 := HeckeWeil.Money.payLeaf 0 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276088216046 (log (log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq576 := HeckeWeil.Money.payRight _ _ _ qq58 _ (HeckeWeil.Money.payLeft _ _ _ qq62 _ qq575)
     have qq577 := HeckeWeil.Money.payLeft _ _ _ qq507 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq576)
     have qq578 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq574 (HeckeWeil.Money.payRight _ _ _ qq573 _ qq577)
     have qq584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have qq588 := fun (qq579 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq580 : HeckeWeil.Money.scale 10000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq582 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq579 :);
       have qq583 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq580 :); have qq587 := (fun (qq581 : HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have qq585 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq584 qq581 :);
       have qq586 := (HeckeWeil.Money.stepTT _ _ _ qq582 (HeckeWeil.Money.stepTL _ _ _ qq583 qq585) :); (HeckeWeil.Money.crash _ qq586 :) :); (HeckeWeil.Money.refuteLe _ _ qq587 :)
     have qq589 := HeckeWeil.Money.protectCut _ qq588 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq590 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq521 1) HeckeWeil.Money.DB.onePos qq589
     have qq591 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq568 qq578 qq590
     have qq592 := HeckeWeil.Money.payRight _ _ _ qq30 _ (@HeckeWeil.Money.payLeft 573669247775013928266677027783978593208919654400000 qq33 _ qq39 qq31
       (@HeckeWeil.Money.payRight 573669247775013928266677027783978593208919654400000 qq32 _ _ qq31 (@HeckeWeil.Money.payLeaf 573669247775013928266677027783978593208919656174592 573669247775013928266677027783978593208919654400000 qq31)))
     let qq593 := qq72 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260991901104622
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq17
     let qq594 := qq64 + qq507
     have qq595 := HeckeWeil.Money.payLeft _ _ _ qq594 _ (HeckeWeil.Money.payRight _ _ _ qq593 _ qq592)
     have qq596 := HeckeWeil.Money.payLeaf 5736692477750139282666770277839785932089196526254080000000000000000000000000000000000000000000000000573669247775013928266677027783978593208919654400000 573669247775013928266677027783978593208919654400000 1
     have qq597 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260991901104622
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq596)
     have qq598 := HeckeWeil.Money.payLeft _ _ _ qq567 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq597)
     have qq599 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq595 (HeckeWeil.Money.payLeft _ _ _ qq594 _ qq598)
     have qq600 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974399999999999999999999999999999999999999999999999999927397903001149939525008267488924800359519276137904622 73429663715201782818134659556349259930741715763200000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq601 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq600
     have qq602 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payRight _ _ _ qq482 _ qq601)
     have qq603 := HeckeWeil.Money.payLeft _ _ _ qq594 _ (HeckeWeil.Money.payLeft _ _ _ qq567 _ qq602)
     let qq604 := qq573 + qq594
     have qq605 := HeckeWeil.Money.payScale 573669247775013928266677027783978593208919654400000 128 qq604 (qq482 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260991901104622
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq17 + qq567 + qq594) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq603
     have qq606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq599 (HeckeWeil.Money.payNeg _ _ _ _ qq605)
     have qq607 := HeckeWeil.Money.payScale 1685862400000 340282366920938463463374607431768211456 (qq593 + qq41 + qq594) qq604 (qq31 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) qq606
     have qq608 := HeckeWeil.Money.payLeft _ _ _ qq594 _ (@HeckeWeil.Money.payLeft 1685862400000 qq593 _ qq41 qq5 (@HeckeWeil.Money.payLeft 1685862400000 _ _ qq17 qq5 (@HeckeWeil.Money.payLeft 1685862400000 qq72 qq74 _ qq5 qq6)))
     have qq613 := fun (qq609 : 0 < qq66) => have qq612 := (fun (qq610 : qq5 ≤ 0) => have qq611 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 39999999999 0 qq5) qq610 :); (HeckeWeil.Money.absurdLe _ _ qq611 qq609 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq612 :)
     have qq616 := HeckeWeil.Money.payLeaf 21295104 21295104 (log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq617 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq616
     have qq618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 3549184 (log (HeckeWeil.Money.NormLemma.qp 4095 0))) _ qq617
     have qq619 := HeckeWeil.Money.payRight _ _ _ qq64 _ (HeckeWeil.Money.payRight _ _ _ qq69 _ qq618)
     let qq620 := qq74 + (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260991901104622
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq17 + qq41
     let qq621 := qq620 + qq70
     have qq622 := HeckeWeil.Money.payScale 5199 4096 qq621 (qq620 + qq594) (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq620 _ qq619)
     have qq623 := HeckeWeil.Money.payLeaf 8275667163517223431429270452740602902609919974400000000000000000000000000000000000000000000000000000827566716351722343142927045274060290260991901104622 98895378 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq624 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 573669247775013928266677027783978593208919652625408
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq623
     have qq625 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payRight _ _ _ qq74 _ qq624)
     have qq626 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq625)
     have qq627 := HeckeWeil.Money.payScale 5199 19022 qq621 qq75 (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq626
     have qq628 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have qq629 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq622 qq627 qq628
     have qq634 := fun (qq1 : ¬qq3 ≤ 1 / Param.P u ^ 10000) => have qq306 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq305 qq1) :); have qq307 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.stepLT _ _ _ qq278 qq306) :); have qq308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq267 qq277 (HeckeWeil.Money.weakenEq _ _ qq307) :); have qq321 := (HeckeWeil.Money.protectCut _ qq320
       (HeckeWeil.Money.stepLT _ _ _ qq278 qq306) :); have qq322 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq321) :); have qq323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq276
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq311 qq315) qq322 :); have qq337 := (HeckeWeil.Money.protectCut _ qq336 qq321 (@sqrt_nonneg _) :); have qq338 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq337) :);
       have qq339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq315 qq330 qq338 :); have qq340 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq263 qq308) (HeckeWeil.Money.stepLL _ _ _ qq323 qq339) :);
       have qq368 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ qq359 qq337 qq361) (HeckeWeil.Money.weakenEq _ _ qq367) :); have qq369 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq368) :);
       have qq370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq344 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq348 qq353) qq369 :); have qq389 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq359 qq337 qq361) :);
       have qq390 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq388 qq337 qq389) :); have qq391 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184 _ _ _ qq44
       (@HeckeWeil.Money.payLeft 3549184 _ qq343 qq352 qq44 (HeckeWeil.Money.payLeft _ _ _ qq274 _ qq328))) qq382 (HeckeWeil.Money.weakenEq _ _ qq390) :); have qq407 := (HeckeWeil.Money.stepLL _ _ _ qq389
       (HeckeWeil.Money.weakenEq _ _ qq367) :); have qq408 := (HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.protectCut _ qq406 qq407) :); have qq409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq395 qq401 (HeckeWeil.Money.flipEq _ _ qq408) :);
       have qq466 := (HeckeWeil.Money.protectCut _ qq455 (HeckeWeil.Money.DB.mulScale 39999999999 0 qq5) qq367 (HeckeWeil.Money.DB.rpLog _ _ _ qq456 qq457) (HeckeWeil.Money.protectCut _ qq359 qq337 qq361) qq465 :);
       have qq467 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq466) :); have qq468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq412 qq416) qq421 qq467 :);
       have qq469 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq370 qq391) (HeckeWeil.Money.stepLL _ _ _ qq409 qq468) :); have qq504 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ qq359 qq337 qq361)
       (HeckeWeil.Money.weakenEq _ _ qq367) :); have qq505 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184 _ _ qq484 _ (@HeckeWeil.Money.payLeft 3549184 _ qq474 _ _
       (@HeckeWeil.Money.payLeft 3549184 qq54 qq374 qq473 _ qq325))) qq503 qq504 :); have qq513 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq508 (HeckeWeil.Money.payRight _ _ _ qq510 _ qq509) (HeckeWeil.Money.DB.logPosLt _ _ qq512 qq306) :);
       have qq514 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq486 qq499) (HeckeWeil.Money.stepLT _ _ _ qq505 qq513) :); have qq539 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq521 _ _ _ (HeckeWeil.Money.Bridge.right 1)
       (HeckeWeil.Money.protectCut _ qq527 qq466 qq528) qq538 :); have qq540 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq510 _ qq517) qq520 qq539 :); have qq564 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
       (HeckeWeil.Money.Bridge.right qq60) _ _ _ (HeckeWeil.Money.Bridge.right qq5) qq466 qq563 :); have qq565 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq546 qq549 qq564 :); have qq614 := (HeckeWeil.Money.Bridge.tangent _ _ _
       (HeckeWeil.Money.Bridge.right qq5) 128 (HeckeWeil.Money.protectCut _ qq613 qq368) :); have qq615 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq607 qq608 qq614 :); have qq630 := (HeckeWeil.Money.stepTL _ _ _ qq591
       (HeckeWeil.Money.stepLL _ _ _ qq615 qq629) :); have qq631 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq540 qq565) qq630 :); have qq632 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq340 qq469)
       (HeckeWeil.Money.stepTT _ _ _ qq514 qq631) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq253 qq632) :)
     exact Classical.byContradiction qq634)
  refine ⟨g, phi_gate T g (fun v => ?_), fun e => phi_gate T g (fun v => pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd, hbit, split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact pointwise v 0

lemma radius (i : Vertex u) :
    1 - 1/u.P^2000 ≤ dist (R T p q) (E T p q (dir i)) := by
  obtain ⟨g, hr, he⟩ := translate T p q i
  have h := dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist, dist_comm (R ..), dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have : 1 / u.P^10000 + 1 / u.P^10000 ≤ 1/u.P^2000 := by (set_option backward.isDefEq.respectTransparency false in
                                                           let qq2 := Param.P u ^ 10000
                                                           let qq3 : ℝ := Nat.cast (Param.r u)
                                                           let qq4 := log qq3
                                                           have qq5 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq4
                                                           let qq6 := qq3 ^ 100
                                                           let qq7 := qq6 ^ 2000
                                                           let qq8 := log qq7
                                                           let qq9 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq8
                                                           let qq10 := log qq6
                                                           let qq11 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 qq10
                                                           let qq12 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq11
                                                           have qq13 := HeckeWeil.Money.payRight _ _ _ qq12 _ (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq5)
                                                           let qq14 : ℝ := Nat.cast u.t
                                                           let qq15 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq14
                                                           let qq16 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq15
                                                           let qq17 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + qq16
                                                           let qq18 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq17
                                                           let qq19 := qq7⁻¹
                                                           let qq20 := log qq19
                                                           let qq21 := qq6 ^ 10000
                                                           let qq22 := log qq21
                                                           let qq23 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22
                                                           let qq24 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20 + qq23
                                                           let qq25 := qq21⁻¹
                                                           let qq26 := log qq25
                                                           let qq27 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq14)
                                                           let qq28 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq27
                                                           let qq29 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26 + qq28
                                                           let qq30 := qq24 + qq29
                                                           let qq31 := log qq15
                                                           let qq32 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq31
                                                           let qq33 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32
                                                           let qq34 := log qq14
                                                           let qq35 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq34
                                                           let qq36 := qq35 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           let qq37 := qq33 + qq36
                                                           let qq38 := qq30 + qq37
                                                           have qq39 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq13)
                                                           let qq40 := HeckeWeil.Money.scale 0 qq4
                                                           let qq41 := qq40 + qq9
                                                           let qq42 := qq12 + qq41
                                                           let qq43 := qq18 + qq42
                                                           let qq44 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq4 + qq9
                                                           let qq45 := qq12 + qq44
                                                           let qq46 := qq18 + qq45
                                                           have qq47 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742080000 100
                                                             (qq43 + qq38) (qq46 + qq38) qq4 qq39
                                                           have qq48 := HeckeWeil.Money.payRight _ _ _ qq18 _
                                                             (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742080000 qq12 _ qq41 qq10
                                                             (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742080000 qq11 _ _ qq10
                                                             (@HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742080000 qq10)))
                                                           have qq49 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq3 100)
                                                           have qq50 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq47 (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq48) qq49
                                                           let qq51 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (log 1) + HeckeWeil.Money.scale 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680000 qq10
                                                           have qq52 := HeckeWeil.Money.payRight _ _ _ qq51 _
                                                             (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ qq9 qq40 qq8
                                                             (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq8))
                                                           have qq53 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq52)
                                                           have qq54 := HeckeWeil.Money.payLeaf 153127065114422308558518573344295695155199999999999999999999999999999999999999999999999999999999998635392846526314155049905881784974483054919680000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 qq10
                                                           have qq55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq54
                                                           let qq56 := HeckeWeil.Money.scale 0 qq8
                                                           let qq57 := qq40 + qq56
                                                           have qq58 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq55)
                                                           let qq59 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (log 1) + HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200000 qq10
                                                           have qq60 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2000
                                                             (qq18 + (qq51 + qq57) + qq38) (qq18 + (qq59 + qq57) + qq38) qq10 (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq58)
                                                           have qq61 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq6 2000)
                                                           have qq62 := HeckeWeil.Money.stepLL _ _ _ qq50 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq53 qq60 qq61)
                                                           have qq63 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq8
                                                           have qq64 := HeckeWeil.Money.payRight _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq63)
                                                           have qq65 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq64)
                                                           have qq66 := HeckeWeil.Money.payLeft _ _ _ qq37 _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq24 _ qq29 qq20
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ qq23 qq20
                                                             (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20)))
                                                           let qq67 := qq18 + (qq59 + qq41)
                                                           have qq68 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq65) (HeckeWeil.Money.payRight _ _ _ qq67 _ qq66) (@HeckeWeil.Money.flipEq qq20 _ (@log_inv qq7))
                                                           have qq69 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 qq10
                                                           have qq70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq69
                                                           have qq71 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq70)
                                                           let qq72 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq20
                                                           let qq73 := qq72 + qq23
                                                           let qq74 := qq73 + qq29 + qq37
                                                           have qq75 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 10000
                                                             (qq43 + qq74) (qq67 + qq74) qq10 (HeckeWeil.Money.payLeft _ _ _ qq74 _ qq71)
                                                           have qq76 := HeckeWeil.Money.payLeft _ _ _ qq37 _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq73 _ qq29 qq22
                                                             (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq23 _ qq72 qq22
                                                             (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22)))
                                                           have qq77 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq75 (HeckeWeil.Money.payRight _ _ _ qq43 _ qq76) (@HeckeWeil.Money.flipEq qq22 _ (@HeckeWeil.Money.DB.powLog qq6 10000))
                                                           have qq78 := HeckeWeil.Money.stepLL _ _ _ qq62 (HeckeWeil.Money.stepLL _ _ _ qq68 qq77)
                                                           have qq79 := HeckeWeil.Money.payRight _ _ _
                                                             (qq72 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 qq22) _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ qq28 qq26
                                                             (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26))
                                                           have qq80 := HeckeWeil.Money.payRight _ _ _ qq43 _ (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq79)
                                                           have qq81 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq22
                                                           let qq82 := HeckeWeil.Money.scale 0 qq26
                                                           let qq83 := qq82 + qq28
                                                           have qq84 := HeckeWeil.Money.payLeft _ _ _ qq83 _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq81)
                                                           have qq85 := HeckeWeil.Money.payRight _ _ _ qq43 _ (HeckeWeil.Money.payLeft _ _ _ qq37 _ qq84)
                                                           have qq86 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq80 (HeckeWeil.Money.payNeg _ _ _ _ qq85) (@HeckeWeil.Money.weakenEq qq26 _ (@log_inv qq21))
                                                           have qq87 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                           have qq88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq87
                                                           have qq89 := HeckeWeil.Money.payLeft _ _ _ qq42 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq88)
                                                           let qq90 := qq73 + qq83
                                                           let qq91 := qq90 + qq37
                                                           let qq92 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq17
                                                           let qq93 := qq92 + qq42
                                                           let qq94 := qq93 + qq91
                                                           have qq95 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq94
                                                             (qq43 + qq91) 1 (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq89)
                                                           have qq96 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           have qq97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ qq96
                                                           have qq98 := HeckeWeil.Money.payLeft _ _ _ qq42 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq97)
                                                           have qq99 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq94
                                                             (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq17 + qq42 + qq91)
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq98)
                                                           have qq100 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq95 qq99 (@HeckeWeil.Money.flipEq _ _
                                                             (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                           have qq101 := HeckeWeil.Money.payRight _ _ _ qq90 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq36 _ qq33 _
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq35 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           have qq102 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq98) (HeckeWeil.Money.payRight _ _ _ qq93 _ qq101) (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                                           have qq103 := HeckeWeil.Money.payRight _ _ _ qq92 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq12 _ qq41 _
                                                             (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq11 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           let qq104 := qq33 + (qq35 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                           let qq105 := qq90 + qq104
                                                           have qq106 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ qq105 _ qq103)
                                                             (HeckeWeil.Money.flipEq _ _ log_one)
                                                           have qq107 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq86 qq100) (HeckeWeil.Money.stepLL _ _ _ qq102 qq106)
                                                           have qq108 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq15
                                                           have qq109 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq108
                                                           have qq110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq109
                                                           let qq111 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq11
                                                           let qq112 := qq111 + qq41
                                                           have qq113 := HeckeWeil.Money.payLeft _ _ _ qq105 _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq110)
                                                           have qq114 := HeckeWeil.Money.payLeft _ _ _ qq104 _
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq83 _ qq73 qq27
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq28 _ qq82 qq27
                                                             (@HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq27)))
                                                           let qq115 := HeckeWeil.Money.scale 0 qq15
                                                           let qq116 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq115) + qq112
                                                           have qq117 := HeckeWeil.Money.NormLemma.ticomm qq14 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq118 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have qq119 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118)
                                                           have qq120 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq113 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq114) qq119
                                                           have qq121 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           let qq122 := HeckeWeil.Money.scale 0 qq34 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have qq123 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq121)
                                                           let qq124 := qq73 + (qq82 + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999999999999999999999999999999999999999999999999999878701586357894591559991633936442176271548416000000 qq27)
                                                           have qq125 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq123)
                                                           have qq126 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq34
                                                           have qq127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq126
                                                           have qq128 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payRight _ _ _ qq33 _ qq127)
                                                           have qq129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq125 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq128)
                                                           have qq130 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq31
                                                           have qq131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq130
                                                           have qq132 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payLeft _ _ _ qq122 _ qq131)
                                                           have qq141 := fun (qq133 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq134 : HeckeWeil.Money.scale 10000 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq136 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq133 :); have qq137 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                             (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq134 :); have qq140 := (fun (qq135 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq138 := (HeckeWeil.Money.stepTL _ _ _ qq137
                                                             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq135) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq136 qq138) :) :); (HeckeWeil.Money.refuteLe _ _ qq140 :)
                                                           have qq142 := HeckeWeil.Money.protectCut _ qq141 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                           have qq143 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                           have qq144 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                           have qq145 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq144
                                                           have qq146 := HeckeWeil.Money.NormLemma.tr _ _ _ qq145 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                           have qq147 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq146
                                                           have qq148 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq147) (HeckeWeil.Money.NormLemma.rr qq14)
                                                           have qq149 := HeckeWeil.Money.Translate.yes _ _ qq148 (Param.t_big u)
                                                           have qq150 := HeckeWeil.Money.DB.mulPP _ _ qq142 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq149)
                                                           have qq151 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq150)
                                                           have qq152 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq129 (HeckeWeil.Money.payRight _ _ _ qq116 _ qq132) qq151
                                                           have qq153 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq115 _ qq153)
                                                           let qq155 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq31
                                                           let qq156 := qq124 + (qq155 + qq122)
                                                           have qq157 := HeckeWeil.Money.payLeft _ _ _ qq156 _ (HeckeWeil.Money.payLeft _ _ _ qq112 _ qq154)
                                                           let qq158 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq115
                                                           let qq159 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq158 + qq112 + qq156
                                                           have qq160 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq159
                                                             (qq116 + qq156) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq157
                                                           have qq161 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                           have qq162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq161
                                                           have qq163 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq162)
                                                           let qq164 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq158
                                                           let qq165 := qq164 + qq112
                                                           have qq166 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq159
                                                             (qq165 + qq156) 1 (HeckeWeil.Money.payLeft _ _ _ qq156 _ qq163)
                                                           have qq167 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq160 qq166 HeckeWeil.Money.LogConst.upper
                                                           have qq168 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq34) _ qq168
                                                           have qq170 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payRight _ _ _ qq155 _ qq169)
                                                           have qq171 := HeckeWeil.Money.payRight _ _ _ qq165 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq124 qq34
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq36 qq155 qq34 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq35 _ qq34 qq126)))
                                                           have qq172 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq165 _ qq170) qq171 (@HeckeWeil.Money.DB.logPosLe _ qq14 (@exp_pos _) qq149)
                                                           have qq173 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq120 qq152) (HeckeWeil.Money.stepTL _ _ _ qq167 qq172)
                                                           let qq174 := qq155 + qq36
                                                           have qq175 := HeckeWeil.Money.payLeft _ _ _ qq174 _
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq83 _ qq73 qq27
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq28 _ qq82 qq27
                                                             (@HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq27)))
                                                           have qq176 := HeckeWeil.Money.DB.rpPos _ qq14 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have qq177 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq14)
                                                           have qq178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq177
                                                           have qq179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq178
                                                           have qq180 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq179
                                                           have qq181 := HeckeWeil.Money.Translate.yes _ _ qq180 (Param.r_eq u)
                                                           have qq182 := HeckeWeil.Money.DB.logPosLe _ _ qq176 (HeckeWeil.Money.flipEq _ _ qq181)
                                                           have qq183 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq165 _ qq175)
                                                             (@HeckeWeil.Money.payLeft 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq165 _ _ qq4
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq112 _ qq164 qq4
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208000000 qq41 qq44 qq111 qq4
                                                             (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq5)))) qq182
                                                           have qq184 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774207998267 qq15
                                                           have qq185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq184
                                                           have qq186 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq185
                                                           let qq187 := qq111 + qq44
                                                           let qq188 := qq90 + qq174
                                                           have qq189 := HeckeWeil.Money.payLeft _ _ _ qq188 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq186)
                                                           have qq190 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payZero 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774207998267 _) qq189 qq150
                                                           have qq191 := HeckeWeil.Money.payLeft _ _ _ qq83 _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ qq72 qq23 qq20
                                                             (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq20))
                                                           let qq192 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774207998267 qq15
                                                           let qq193 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + qq192) + qq187
                                                           have qq194 := HeckeWeil.Money.payRight _ _ _ qq193 _ (HeckeWeil.Money.payLeft _ _ _ qq174 _ qq191)
                                                           have qq195 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq196 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq195)
                                                           let qq197 := qq24 + qq83 + qq174
                                                           have qq198 := HeckeWeil.Money.payLeft _ _ _ qq197 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq196)
                                                           let qq199 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq192) + qq187
                                                           have qq200 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                                             (qq193 + qq197) (qq199 + qq197) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq198
                                                           have qq201 := HeckeWeil.Money.payRight _ _ _ qq24 _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq82 _ qq28 qq26
                                                             (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 qq26))
                                                           have qq202 := HeckeWeil.Money.payRight _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq174 _ qq201)
                                                           have qq203 := HeckeWeil.Money.stepTL _ _ _ qq176 (HeckeWeil.Money.flipEq _ _ qq181)
                                                           have qq204 := HeckeWeil.Money.DB.evenPos _ 2000 (HeckeWeil.Money.DB.evenPos _ 100 qq203)
                                                           have qq205 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq7) qq204
                                                           let qq207 := qq25 + qq25
                                                           let qq210 := HeckeWeil.Money.scale 2 qq25
                                                           let qq211 := HeckeWeil.Money.scale 1 qq19
                                                           have qq212 := HeckeWeil.Money.payLeft _ _ _ qq211 _ (HeckeWeil.Money.payLeaf 0 1 qq207)
                                                           let qq213 := HeckeWeil.Money.scale 0 qq207
                                                           let qq214 := qq213 + qq211
                                                           have qq215 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payLeaf 2 1 qq25)
                                                           have qq216 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payLeaf 3 1 qq25)
                                                           have qq218 := HeckeWeil.Money.payRight _ _ _ qq213 _ (HeckeWeil.Money.payLeaf 0 1 qq19)
                                                           let qq219 := HeckeWeil.Money.scale 4 qq25
                                                           let qq220 := HeckeWeil.Money.scale 0 qq19
                                                           have qq221 := HeckeWeil.Money.payLeft _ _ _ qq220 _ (HeckeWeil.Money.payLeaf 0 1 qq207)
                                                           let qq223 := HeckeWeil.Money.scale 1 qq207
                                                           let qq224 := qq223 + qq220
                                                           have qq225 := HeckeWeil.Money.payScale 1 2 (qq210 + qq224) (qq219 + qq224) qq25 (@HeckeWeil.Money.payLeft 2 qq210 qq219 _ qq25 (@HeckeWeil.Money.payLeaf 2 2 qq25))
                                                           have qq226 := HeckeWeil.Money.payRight _ _ _ qq223 _ (HeckeWeil.Money.payLeaf 0 1 qq19)
                                                           have qq227 := HeckeWeil.Money.payRight 1 qq224 (qq223 + qq211) qq210 qq19 qq226
                                                           have qq231 := fun (qq206 : qq207 = qq207) (qq208 : qq19 < qq207) => have qq217 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq210 _ qq212)
                                                             (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq215 qq216) (HeckeWeil.Money.weakenEq _ _ qq206) :); have qq222 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (HeckeWeil.Money.payRight _ _ _ qq219 _ qq218) (HeckeWeil.Money.payRight _ _ _ qq219 _ qq221) qq208 :); have qq230 := (fun (qq209 : qq210 ≤ qq19) =>
                                                             have qq228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq225 qq227 qq209 :); have qq229 := (HeckeWeil.Money.stepLT _ _ _ qq217 (HeckeWeil.Money.stepTL _ _ _ qq222 qq228) :);
                                                             (HeckeWeil.Money.crash _ qq229 :) :); (HeckeWeil.Money.refuteLe _ _ qq230 :)
                                                           have qq232 := HeckeWeil.Money.Translate.rpowN (Param.P u) 10000
                                                           have qq233 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                           have qq234 := HeckeWeil.Money.NormLemma.tr _ _ _ qq233 (HeckeWeil.Money.NormLemma.rpnat qq3 99)
                                                           have qq235 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq234
                                                           have qq236 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq235 (HeckeWeil.Money.NormLemma.qp_nat 9999)
                                                           have qq237 := HeckeWeil.Money.NormLemma.tr _ _ _ qq236 (HeckeWeil.Money.NormLemma.rpnat qq6 9999)
                                                           have qq238 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ qq232 qq237
                                                           have qq239 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq238)
                                                           have qq240 := HeckeWeil.Money.NormLemma.tr _ _ _ qq239 (HeckeWeil.Money.NormLemma.ti1' qq25)
                                                           have qq241 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 qq2) qq240
                                                           have qq242 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq241 qq241
                                                           have qq243 := HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ 2000)
                                                           have qq244 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN
                                                             (Param.P u) 2000) (@HeckeWeil.Money.NormLemma.tr _ _ qq7 (@HeckeWeil.Money.NormLemma.co₂ _ _ qq6 _ _ qq235 (@HeckeWeil.Money.NormLemma.qp_nat 1999))
                                                             (@HeckeWeil.Money.NormLemma.rpnat qq6 1999))
                                                           have qq245 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq244)
                                                           have qq246 := HeckeWeil.Money.NormLemma.tr _ _ _ qq245 (HeckeWeil.Money.NormLemma.ti1' qq19)
                                                           have qq247 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq242 (HeckeWeil.Money.NormLemma.tr _ _ _ qq243 qq246)
                                                           have qq252 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                           have qq253 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq252
                                                           let qq254 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq192
                                                           have qq255 := HeckeWeil.Money.payLeft _ _ _ qq187 _ (HeckeWeil.Money.payLeft _ _ _ qq254 _ qq253)
                                                           let qq256 := qq30 + qq174
                                                           have qq257 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ qq31
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq174 qq30 qq31
                                                             (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq155 qq36 qq31 qq131))) (HeckeWeil.Money.payLeft _ _ _ qq256 _ qq255)
                                                           have qq258 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq259 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq192 _ qq258)
                                                           have qq260 := HeckeWeil.Money.payLeft _ _ _ qq256 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq259)
                                                           let qq261 := qq199 + qq256
                                                           have qq262 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq261
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq254 + qq187 + qq256) (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) qq260
                                                           have qq263 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq257 (HeckeWeil.Money.payNeg _ _ _ _ qq262)
                                                           let qq264 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq254 + qq187
                                                           let qq265 := qq30 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq32 + qq36)
                                                           have qq266 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq264 + qq265) qq261 (qq31 + 1 + -HeckeWeil.Money.scale 128 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) qq263
                                                           have qq267 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774207998267 1733 qq15
                                                           have qq268 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq267
                                                           have qq269 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq268
                                                           have qq270 := HeckeWeil.Money.payLeft _ _ _ qq265 _ (HeckeWeil.Money.payLeft _ _ _ qq187 _ qq269)
                                                           have qq271 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq266 qq270 (@HeckeWeil.Money.Bridge.tangent _ qq15 qq31 (@HeckeWeil.Money.Bridge.right qq15) 128 qq150)
                                                           have qq272 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                                                           have qq273 := HeckeWeil.Money.payLeft _ _ _ qq44 _ (HeckeWeil.Money.payLeft _ _ _ qq11 _ qq272)
                                                           let qq274 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq16)
                                                           have qq275 := HeckeWeil.Money.payLeft _ _ _ qq265 _ (HeckeWeil.Money.payRight _ _ _ qq274 _ qq273)
                                                           have qq276 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq277 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq16 _ qq276)
                                                           have qq278 := HeckeWeil.Money.payLeft _ _ _ qq265 _ (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq277)
                                                           have qq279 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq274 + qq45 + qq265) (qq46 + qq265) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq278
                                                           have qq280 := HeckeWeil.Money.payRight _ _ _ qq46 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq37 qq30 _
                                                             (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq33 qq36 _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq121)))
                                                           have qq281 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           let qq293 := HeckeWeil.Money.scale 177240000 qq10
                                                           have qq294 := HeckeWeil.Money.payRight _ _ _ qq293 _ (HeckeWeil.Money.payLeaf 0 14179200000 qq4)
                                                           let qq295 := HeckeWeil.Money.scale 14179200000 qq15
                                                           have qq296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (HeckeWeil.Money.payRight _ _ _ qq295 _ qq294)
                                                           let qq297 := HeckeWeil.Money.scale 17724 qq8
                                                           let qq298 := HeckeWeil.Money.scale 17724 qq20
                                                           let qq299 := qq297 + qq298
                                                           let qq300 := HeckeWeil.Money.scale 17724 qq22
                                                           let qq301 := HeckeWeil.Money.scale 14179200000 qq27
                                                           let qq302 := qq300 + (HeckeWeil.Money.scale 17724 qq26 + qq301)
                                                           let qq303 := qq299 + qq302
                                                           let qq304 := qq293 + qq40
                                                           let qq305 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq295 + qq304)
                                                           let qq306 := qq293 + HeckeWeil.Money.scale 14179200000 qq4
                                                           let qq307 := qq295 + qq306
                                                           have qq308 := HeckeWeil.Money.payScale 141792000 100 (qq305 + qq303) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + qq307 + qq303) qq4 (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq296)
                                                           have qq309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (@HeckeWeil.Money.payRight 141792000 qq304 _ qq295 qq10 (@HeckeWeil.Money.payLeft 141792000 qq293 _ qq40 qq10 (@HeckeWeil.Money.payLeaf 177240000 141792000 qq10)))
                                                           let qq311 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq295 + (HeckeWeil.Money.scale 319032000 qq10 + qq40))
                                                           have qq312 := HeckeWeil.Money.payRight _ _ _ qq311 _ (@HeckeWeil.Money.payLeft 17724 _ qq299 qq302 qq8 (@HeckeWeil.Money.payLeft 17724 qq56 qq297 qq298 qq8
                                                             (@HeckeWeil.Money.payLeaf 0 17724 qq8)))
                                                           have qq313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (@HeckeWeil.Money.payRight 35448000 _ _ qq295 qq10 (@HeckeWeil.Money.payLeft 35448000 _ _ qq40 qq10 (@HeckeWeil.Money.payLeaf 319032000 35448000 qq10)))
                                                           let qq314 := qq56 + qq298 + qq302
                                                           let qq315 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq295 + (HeckeWeil.Money.scale 354480000 qq10 + qq40))
                                                           have qq316 := HeckeWeil.Money.payScale 17724 2000 (qq311 + qq314) (qq315 + qq314) qq10 (HeckeWeil.Money.payLeft _ _ _ qq314 _ qq313)
                                                           have qq318 := HeckeWeil.Money.payRight _ _ _ qq315 _ (@HeckeWeil.Money.payLeft 17724 _ qq299 qq302 qq8 (@HeckeWeil.Money.payLeft 17724 qq56 qq297 qq298 qq8
                                                             (@HeckeWeil.Money.payLeaf 0 17724 qq8)))
                                                           have qq319 := HeckeWeil.Money.payRight _ _ _ qq315 _ (@HeckeWeil.Money.payLeft 17724 qq299 _ qq302 qq20 (@HeckeWeil.Money.payRight 17724 qq298 _ qq297 qq20
                                                             (@HeckeWeil.Money.payLeaf 17724 17724 qq20)))
                                                           have qq321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (@HeckeWeil.Money.payRight 177240000 qq304 _ qq295 qq10 (@HeckeWeil.Money.payLeft 177240000 qq293 _ qq40 qq10 (@HeckeWeil.Money.payLeaf 177240000 177240000 qq10)))
                                                           let qq322 := qq297 + HeckeWeil.Money.scale 35448 qq20
                                                           let qq323 := qq322 + qq302
                                                           have qq324 := HeckeWeil.Money.payScale 17724 10000 (qq305 + qq323) (qq315 + qq323) qq10 (HeckeWeil.Money.payLeft _ _ _ qq323 _ qq321)
                                                           have qq325 := HeckeWeil.Money.payRight _ _ _ qq305 _ (@HeckeWeil.Money.payRight 17724 qq302 _ qq322 qq22 (@HeckeWeil.Money.payLeft 17724 qq300 _ _ qq22
                                                             (@HeckeWeil.Money.payLeaf 17724 17724 qq22)))
                                                           have qq327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 qq22) _ (@HeckeWeil.Money.payLeft 17724 qq82 _ qq301 qq26 (@HeckeWeil.Money.payLeaf 0 17724 qq26))
                                                           have qq328 := HeckeWeil.Money.payRight _ _ _ qq305 _ (HeckeWeil.Money.payRight _ _ _ qq322 _ qq327)
                                                           let qq329 := qq82 + qq301
                                                           have qq330 := HeckeWeil.Money.payLeft _ _ _ qq329 _ (HeckeWeil.Money.payLeaf 17724 17724 qq22)
                                                           have qq331 := HeckeWeil.Money.payRight _ _ _ qq305 _ (HeckeWeil.Money.payRight _ _ _ qq322 _ qq330)
                                                           have qq335 := HeckeWeil.Money.payLeft _ _ _ qq304 _ (HeckeWeil.Money.payLeaf 0 14179200000 qq15)
                                                           have qq336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq335
                                                           let qq337 := qq300 + qq329
                                                           let qq338 := qq322 + qq337
                                                           have qq339 := HeckeWeil.Money.payRight _ _ _ qq322 _ (@HeckeWeil.Money.payRight 14179200000 qq329 _ qq300 qq27 (@HeckeWeil.Money.payRight 14179200000 qq301 _ qq82 qq27
                                                             (@HeckeWeil.Money.payLeaf 14179200000 14179200000 qq27)))
                                                           let qq340 := qq115 + qq304
                                                           let qq341 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq340
                                                           have qq343 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                                           let qq344 := qq322 + (qq300 + (qq82 + HeckeWeil.Money.scale 28358400000 qq27))
                                                           have qq345 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq340 _ qq343)
                                                           let qq346 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq340 + qq344
                                                           have qq347 := HeckeWeil.Money.payScale 1 6931 qq346 (qq341 + qq344) 1 qq345
                                                           have qq348 := HeckeWeil.Money.payLeaf 27724 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq348
                                                           have qq350 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq340 _ qq349)
                                                           let qq351 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq340
                                                           have qq352 := HeckeWeil.Money.payScale 1 10000 qq346 (qq351 + qq344) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq350
                                                           have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (HeckeWeil.Money.payRight _ _ _ qq115 _ qq294)
                                                           have qq357 := HeckeWeil.Money.payZero 14179200000 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq115 + qq306) + qq338)
                                                           have qq358 := HeckeWeil.Money.payLeft _ _ _ qq306 _ (HeckeWeil.Money.payLeaf 0 14179200000 qq15)
                                                           have qq359 := HeckeWeil.Money.payRight 14179200000 (qq115 + qq306) qq307 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) qq15 qq358
                                                           have qq361 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (@HeckeWeil.Money.payRight 17724 qq298 _ qq297 qq20 (@HeckeWeil.Money.payLeaf 17724 17724 qq20))
                                                           let qq362 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq307
                                                           have qq363 := HeckeWeil.Money.payLeaf 37724 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq363
                                                           let qq365 := qq299 + qq337
                                                           have qq366 := HeckeWeil.Money.payLeft _ _ _ qq365 _ (HeckeWeil.Money.payLeft _ _ _ qq307 _ qq364)
                                                           let qq367 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq307
                                                           have qq368 := HeckeWeil.Money.payScale 17724 1 (qq362 + qq365) (qq367 + qq365) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq366
                                                           have qq369 := HeckeWeil.Money.payRight _ _ _ qq299 _ (@HeckeWeil.Money.payRight 17724 qq329 _ qq300 qq26 (@HeckeWeil.Money.payLeft 17724 qq82 _ qq301 qq26
                                                             (@HeckeWeil.Money.payLeaf 0 17724 qq26)))
                                                           have qq370 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq368 (HeckeWeil.Money.payRight _ _ _ qq367 _ qq369)
                                                           have qq372 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq372
                                                           have qq374 := HeckeWeil.Money.payLeft _ _ _ qq303 _ (HeckeWeil.Money.payLeft _ _ _ qq307 _ qq373)
                                                           have qq375 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq307 + qq303) (qq367 + qq303) (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) qq374
                                                           have qq380 := fun (qq282 : qq10 = HeckeWeil.Money.scale 100 qq4) (qq283 : qq8 = HeckeWeil.Money.scale 2000 qq10) (qq284 : qq20 = -qq8)
                                                             (qq285 : qq22 = HeckeWeil.Money.scale 10000 qq10) (qq286 : qq26 = -qq22) (qq287 : qq27 = qq15) (qq288 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) (qq289 : qq27 ≤ qq4) (qq290 : 0 < qq15) (qq291 : qq20 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq26) =>
                                                             have qq310 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq308 (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq309) (HeckeWeil.Money.flipEq _ _ qq282) :);
                                                             have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq312 qq316 (HeckeWeil.Money.weakenEq _ _ qq283) :); have qq320 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payNeg _ _ _ _ qq318) qq319 (@HeckeWeil.Money.flipEq qq20 _ qq284) :); have qq326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq324 qq325
                                                             (@HeckeWeil.Money.flipEq qq22 _ qq285) :); have qq332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq328 (HeckeWeil.Money.payNeg _ _ _ _ qq331)
                                                             (@HeckeWeil.Money.weakenEq qq26 _ qq286) :); have qq333 := (HeckeWeil.Money.stepLL _ _ _ qq320 (HeckeWeil.Money.stepLL _ _ _ qq326 qq332) :);
                                                             have qq334 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq310 qq317) qq333 :); have qq342 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq336) (HeckeWeil.Money.payRight _ _ _ qq341 _ qq339) (HeckeWeil.Money.flipEq _ _ qq287) :);
                                                             have qq353 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq347 qq352 qq288 :); have qq355 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq351 _ qq339)
                                                             (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq354) qq289 :); have qq356 := (HeckeWeil.Money.stepLT _ _ _ qq342 (HeckeWeil.Money.stepTL _ _ _ qq353 qq355) :);
                                                             have qq360 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq357 (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq359) qq290 :); have qq371 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (HeckeWeil.Money.payRight _ _ _ qq362 _ qq361) qq370 qq291 :); have qq379 := (fun (qq292 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                             have qq376 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq375 (@HeckeWeil.Money.payLeft 6931 _ _ qq303 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq307 _ qq343)) qq292 :);
                                                             have qq377 := (HeckeWeil.Money.stepTT _ _ _ qq360 (HeckeWeil.Money.stepTT _ _ _ qq371 qq376) :); have qq378 := (HeckeWeil.Money.stepLT _ _ _ qq334
                                                             (HeckeWeil.Money.stepTT _ _ _ qq356 qq377) :); (HeckeWeil.Money.crash _ qq378 :) :); (HeckeWeil.Money.refuteLt _ _ qq379 :)
                                                           have qq387 := fun (qq1 : ¬1 / qq2 + 1 / qq2 ≤ 1 / Param.P u ^ 2000) => have qq248 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq247 qq1) :);
                                                             have qq249 := (HeckeWeil.Money.protectCut _ qq231 (HeckeWeil.Money.NormLemma.rr qq207) qq248 :); have qq250 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                             (HeckeWeil.Money.Bridge.right qq19) _ qq210 _ (@HeckeWeil.Money.Bridge.dyadic _ qq25 qq26 (@HeckeWeil.Money.Bridge.right qq25) 1) qq205 qq249 :);
                                                             have qq251 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq194 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq200 qq202) qq250 :); have qq381 := (HeckeWeil.Money.protectCut _ qq380
                                                             (HeckeWeil.Money.DB.powLog qq3 100) (HeckeWeil.Money.DB.powLog qq6 2000) (log_inv qq7) (HeckeWeil.Money.DB.powLog qq6 10000) (log_inv qq21)
                                                             (HeckeWeil.Money.DB.rpLog _ _ _ qq117 qq118) HeckeWeil.Money.LogConst.lower qq182 qq150 qq250 :); have qq382 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                             (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ qq281 2) HeckeWeil.Money.DB.onePos qq381 :); have qq383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq275
                                                             (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq279 qq280) qq382 :); have qq384 := (HeckeWeil.Money.stepTL _ _ _ qq251 (HeckeWeil.Money.stepLL _ _ _ qq271 qq383) :);
                                                             have qq385 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq183 qq190) qq384 :); have qq386 := (HeckeWeil.Money.stepLT _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ qq78 qq107) (HeckeWeil.Money.stepTT _ _ _ qq173 qq385) :); (HeckeWeil.Money.crash _ qq386 :)
                                                           exact Classical.byContradiction qq387)
  linarith

lemma digit (e) : T.digit q p e = u.h * (
    pair (E T p q e) (s.meter.f u p.full) - pair (E T p q e) (s.meter.f u p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.ratio x) (dil u.ratio y) = pair x y := by
    rw [pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le,
      ← mul_assoc u.ratio, ← sq, u.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u p.full = cadd (s.meter.f u p.m) (s.meter.f u p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u p.full) = pair (E T p q 0) (s.meter.f u p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digit q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u p.full) (s.meter.f u p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u p.full) (s.meter.f u p.m)
  have d : dist (s.meter.f u p.full) (s.meter.f u p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

set_option maxHeartbeats 4000000 in
lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digit q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 := Param.P u ^ 10000
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 := Param.h u * (1 / qq2 + 2 / Param.P u ^ 6 + 1 / qq2)
   let qq5 : ℝ := Nat.cast (Param.r u)
   let qq6 := log qq5
   have qq7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1) _
     (HeckeWeil.Money.payLeaf 0 346600 qq6)
   have qq8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq7
   let qq9 := qq5 ^ 100
   let qq10 := log qq9
   let qq11 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + HeckeWeil.Money.scale 10398 qq10
   let qq12 := qq9 ^ 4
   let qq13 := HeckeWeil.Money.scale 1733 (log qq12)
   let qq14 := qq12⁻¹
   let qq15 := qq9 ^ 6
   let qq16 := log qq15
   let qq17 := HeckeWeil.Money.scale 1733 qq16
   let qq18 := HeckeWeil.Money.scale 1733 (log qq14) + qq17
   let qq19 := qq13 + qq18
   let qq20 := qq11 + qq19
   let qq21 := qq15⁻¹
   let qq22 := log qq21
   let qq23 := HeckeWeil.Money.scale 1733 qq22
   let qq24 := HeckeWeil.Money.NormLemma.qp 1 0 * qq21
   let qq25 := log qq24
   let qq26 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq25
   let qq27 := qq23 + qq26
   let qq28 := log qq6
   let qq29 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq28
   let qq30 := qq9 ^ 10000
   let qq31 := qq30⁻¹
   let qq32 := qq31 + qq24
   let qq33 := qq32 + qq31
   let qq34 := qq33 * qq6
   let qq35 := log qq34
   let qq36 := qq29 + HeckeWeil.Money.scale 1733 qq35
   let qq37 := log qq33
   let qq38 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq37
   let qq39 := qq38 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq40 : ℝ := Nat.cast u.t
   let qq41 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq40
   let qq42 := log qq41
   let qq43 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 qq42
   let qq44 := log qq40
   let qq45 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 qq44
   let qq46 := qq45 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq47 := qq43 + qq46
   let qq48 := qq39 + qq47
   let qq49 := qq27 + qq36 + qq48
   have qq50 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payLeft _ _ _ qq20 _ qq8)
   let qq51 := HeckeWeil.Money.scale 0 qq6
   let qq52 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq51
   let qq53 := qq52 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq54 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + HeckeWeil.Money.scale 346600 qq6
   let qq55 := qq54 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq56 := qq55 + qq20
   have qq57 := HeckeWeil.Money.payScale 3466 100 (qq53 + qq20 + qq49) (qq56 + qq49) qq6 qq50
   have qq58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ (HeckeWeil.Money.payLeaf 10398 3466 qq10)
   have qq59 := HeckeWeil.Money.payRight _ _ _ qq53 _ (HeckeWeil.Money.payLeft _ _ _ qq19 _ qq58)
   have qq60 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 100)
   have qq61 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq57 (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq59) qq60
   let qq62 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + HeckeWeil.Money.scale 13864 qq10
   have qq63 := HeckeWeil.Money.payRight _ _ _ qq62 _ (@HeckeWeil.Money.payLeft 1733 _ qq13 qq18 _ (@HeckeWeil.Money.payLeaf 0 1733 _))
   have qq64 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq53 _ qq63)
   have qq65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ (HeckeWeil.Money.payLeaf 13864 6932 qq10)
   let qq66 := HeckeWeil.Money.scale 0 (log qq12) + qq18
   have qq67 := HeckeWeil.Money.payRight _ _ _ qq53 _ (HeckeWeil.Money.payLeft _ _ _ qq66 _ qq65)
   let qq68 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + HeckeWeil.Money.scale 20796 qq10
   have qq69 := HeckeWeil.Money.payScale 1733 4 (qq53 + (qq62 + qq66) + qq49) (qq53 + (qq68 + qq66) + qq49) qq10 (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq67)
   have qq70 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq9 4)
   have qq71 := HeckeWeil.Money.stepLL _ _ _ qq61 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq64 qq69 qq70)
   have qq72 := HeckeWeil.Money.payRight _ _ _ qq68 _ (@HeckeWeil.Money.payLeft 1733 _ qq13 qq18 _ (@HeckeWeil.Money.payLeaf 0 1733 _))
   have qq73 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq53 _ qq72)
   have qq74 := HeckeWeil.Money.payRight _ _ _ qq68 _ (@HeckeWeil.Money.payRight 1733 qq18 _ qq13 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq17 _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   have qq75 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq53 _ qq74)
   have qq76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq73) qq75 (@HeckeWeil.Money.flipEq _ _ (@log_inv qq12))
   have qq77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ (HeckeWeil.Money.payLeaf 10398 10398 qq10)
   let qq78 := HeckeWeil.Money.scale 3466 (log qq14)
   let qq79 := qq13 + (qq78 + qq17)
   have qq80 := HeckeWeil.Money.payRight _ _ _ qq53 _ (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq77)
   let qq81 := qq11 + qq79
   let qq82 := qq53 + qq81
   have qq83 := HeckeWeil.Money.payScale 1733 6 (qq82 + qq49) (qq53 + (qq68 + qq79) + qq49) qq10 (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq80)
   have qq84 := HeckeWeil.Money.payRight _ _ _ qq11 _ (@HeckeWeil.Money.payRight 1733 _ _ qq13 qq16 (@HeckeWeil.Money.payRight 1733 qq17 _ qq78 qq16 (@HeckeWeil.Money.payLeaf 1733 1733 qq16)))
   have qq85 := HeckeWeil.Money.payLeft _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq53 _ qq84)
   have qq86 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq9 6)
   have qq87 := HeckeWeil.Money.stepLL _ _ _ qq76 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq83 qq85 qq86)
   have qq88 := HeckeWeil.Money.payLeft _ _ _ qq48 _ (@HeckeWeil.Money.payLeft 1733 _ qq27 qq36 qq22 (@HeckeWeil.Money.payLeft 1733 _ qq23 qq26 qq22 (@HeckeWeil.Money.payLeaf 0 1733 qq22)))
   have qq89 := HeckeWeil.Money.payRight _ _ _ (qq53 + (qq11 + (qq13 + (qq78 + HeckeWeil.Money.scale 3466 qq16)))) _ qq88
   have qq90 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq89 (@HeckeWeil.Money.payNeg 1733 _ _ qq16 (@HeckeWeil.Money.payLeft 1733 qq82 _ _ qq16 (HeckeWeil.Money.payRight _ _ _ qq53 _ qq84))) (@HeckeWeil.Money.weakenEq qq22 _ (@log_inv qq15))
   have qq91 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq92 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq91)
   let qq93 := HeckeWeil.Money.scale 0 qq22
   let qq94 := qq93 + qq26
   let qq95 := qq94 + qq36
   let qq96 := qq95 + qq48
   have qq97 := HeckeWeil.Money.payLeft _ _ _ qq96 _ (HeckeWeil.Money.payLeft _ _ _ qq81 _ qq92)
   let qq98 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 1 + qq51
   let qq99 := qq98 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq100 := qq99 + qq81
   let qq101 := qq100 + qq96
   have qq102 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq101 (qq82 + qq96) 1 qq97
   have qq103 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq104 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq103
   have qq105 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq104)
   have qq106 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 1 qq101 (qq98 + (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq81 + qq96) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq105)
   have qq107 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq106 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq108 := HeckeWeil.Money.payRight _ _ _ qq39 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq46 _ qq43 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ _ qq45 _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 _)))
   have qq109 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq95 _ qq108)
   have qq110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq105) qq109 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have qq111 := HeckeWeil.Money.payRight _ _ _ qq99 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 qq11 _ qq79 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ _ _ _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 _)))
   let qq112 := qq43 + (qq45 + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq113 := qq39 + qq112
   have qq114 := HeckeWeil.Money.payLeft _ _ _ (qq95 + qq113) _ qq111
   have qq115 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 117941868374797271436405638935850862090647867 _) qq114 (HeckeWeil.Money.flipEq _ _ log_one)
   have qq116 := HeckeWeil.Money.payLeft _ _ _ qq113 _ (@HeckeWeil.Money.payRight 1733 _ qq36 qq94 qq35 (@HeckeWeil.Money.payRight 1733 _ _ qq29 qq35 (@HeckeWeil.Money.payLeaf 0 1733 qq35)))
   let qq117 := HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + HeckeWeil.Money.scale 10398 qq10 + qq79
   let qq118 := qq99 + qq117
   let qq119 := HeckeWeil.Money.scale 0 qq35
   let qq120 := qq29 + qq119
   have qq121 := HeckeWeil.Money.payRight _ _ _ (qq94 + qq120) _ (@HeckeWeil.Money.payLeft 1733 qq39 _ qq112 qq37 (@HeckeWeil.Money.payLeft 1733 qq38 _ _ qq37
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1733 qq37)))
   let qq122 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943555466 qq37
   let qq123 := qq122 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq124 := qq123 + qq112
   have qq125 := HeckeWeil.Money.payLeft _ _ _ qq124 _ (@HeckeWeil.Money.payRight 1733 qq120 _ qq94 qq28 (@HeckeWeil.Money.payLeft 1733 qq29 _ qq119 qq28 (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1733 qq28)))
   have qq126 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq121) (HeckeWeil.Money.payRight _ _ _ qq118 _ qq125)
   have qq127 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq12) (HeckeWeil.Money.DB.evenNN qq9 2)
   have qq128 := HeckeWeil.Money.Translate.rpowN (Param.P u) 10000
   have qq129 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have qq130 := HeckeWeil.Money.NormLemma.tr _ _ _ qq129 (HeckeWeil.Money.NormLemma.rpnat qq5 99)
   have qq131 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq130
   have qq132 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq131 (HeckeWeil.Money.NormLemma.qp_nat 9999)
   have qq133 := HeckeWeil.Money.NormLemma.tr _ _ _ qq132 (HeckeWeil.Money.NormLemma.rpnat qq9 9999)
   let qq134 := Param.X u ^ 100
   have qq135 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq134 (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ qq128 qq133
   have qq136 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq135)
   have qq137 := HeckeWeil.Money.NormLemma.tr _ _ _ qq136 (HeckeWeil.Money.NormLemma.ti1' qq31)
   have qq138 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 qq2) qq137
   have qq139 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq134 (Nat.cast (OfNat.ofNat (nat_lit 6)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 6) (@HeckeWeil.Money.NormLemma.tr _ _ qq15
     (@HeckeWeil.Money.NormLemma.co₂ _ qq134 qq9 _ _ qq131 (@HeckeWeil.Money.NormLemma.qp_nat 5)) (@HeckeWeil.Money.NormLemma.rpnat qq9 5))
   have qq140 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq139)
   have qq141 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 (Param.P u ^ 6)) qq140
   have qq142 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq138 qq141
   have qq143 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq142 qq138
   have qq144 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq6) qq143
   have qq145 := HeckeWeil.Money.NormLemma.tr _ _ _ qq144 (HeckeWeil.Money.NormLemma.ticomm qq6 qq33)
   have qq146 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq134 (Nat.cast (OfNat.ofNat (nat_lit 4)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 4) (@HeckeWeil.Money.NormLemma.tr _ _ qq12
     (@HeckeWeil.Money.NormLemma.co₂ _ qq134 qq9 _ _ qq131 (@HeckeWeil.Money.NormLemma.qp_nat 3)) (@HeckeWeil.Money.NormLemma.rpnat qq9 3))
   have qq147 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq146)
   have qq148 := HeckeWeil.Money.NormLemma.tr _ _ _ qq147 (HeckeWeil.Money.NormLemma.ti1' qq14)
   have qq149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (Param.P u ^ 4)) qq148
   have qq150 := HeckeWeil.Money.Translate.r_le qq4 _ _ _ qq145 qq149
   let qq157 := HeckeWeil.Money.scale 117941868374797271436405638935850862090651333 qq28 + qq119
   have qq158 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (@HeckeWeil.Money.payRight 1733 _ qq26 qq93 qq25
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1733 qq25))
   have qq159 := HeckeWeil.Money.payRight _ _ _ qq118 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq158)
   have qq160 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq160
   have qq162 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq161)
   let qq163 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq25
   have qq164 := HeckeWeil.Money.payLeft _ _ _ (qq93 + qq163 + qq157 + qq124) _ qq162
   have qq165 := HeckeWeil.Money.payLeft _ _ _ qq124 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq157 qq22 (@HeckeWeil.Money.payLeft 1733 qq93 qq23 qq163 qq22 (@HeckeWeil.Money.payLeaf 0 1733 qq22)))
   let qq166 := qq98 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728001733
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117
   have qq167 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq164 (HeckeWeil.Money.payRight _ _ _ qq166 _ qq165)
   have qq168 := HeckeWeil.Money.DB.rpPos _ qq40 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq169 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq40)
   have qq170 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq169
   have qq171 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq170
   have qq172 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq5) qq171
   have qq173 := HeckeWeil.Money.Translate.yes _ _ qq172 (Param.r_eq u)
   have qq174 := HeckeWeil.Money.stepTL _ _ _ qq168 (HeckeWeil.Money.flipEq _ _ qq173)
   have qq175 := HeckeWeil.Money.DB.evenPos _ 6 (HeckeWeil.Money.DB.evenPos _ 100 qq174)
   have qq176 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq15) qq175
   have qq177 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 qq21) qq176
   have qq178 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq177)
   have qq179 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq159 qq167 qq178
   have qq180 := HeckeWeil.Money.payLeaf 0 117941868374797271436405638935850862090647867 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq181 := HeckeWeil.Money.scale 0 qq44
   let qq182 := qq181 + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq183 := HeckeWeil.Money.payLeft _ _ _ (qq43 + qq182) _ (HeckeWeil.Money.payRight _ _ _ qq122 _ qq180)
   let qq184 := qq23 + qq163 + qq157
   have qq185 := HeckeWeil.Money.payRight _ _ _ qq166 _ (HeckeWeil.Money.payRight _ _ _ qq184 _ qq183)
   have qq186 := HeckeWeil.Money.payLeaf 0 117941868374797271436405638935850862090647867 qq44
   have qq187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq186
   have qq188 := HeckeWeil.Money.payRight _ _ _ qq123 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq187)
   have qq189 := HeckeWeil.Money.payRight _ _ _ qq166 _ (HeckeWeil.Money.payRight _ _ _ qq184 _ qq188)
   have qq190 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 qq42
   let qq191 := qq122 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq192 := HeckeWeil.Money.payRight _ _ _ qq191 _ (HeckeWeil.Money.payLeft _ _ _ qq182 _ qq190)
   have qq193 := HeckeWeil.Money.payRight _ _ _ qq166 _ (HeckeWeil.Money.payRight _ _ _ qq184 _ qq192)
   let qq195 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq40)
   have qq199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq41) _ (HeckeWeil.Money.payLeaf 0 1 qq195)
   let qq200 := HeckeWeil.Money.scale 1 qq6
   have qq201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq195) _ (HeckeWeil.Money.payLeaf 1 1 qq41)
   have qq207 := fun (qq194 : qq195 = qq41) (qq196 : 0 < qq6) (qq197 : qq6 ≤ qq195) => have qq202 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq199) (HeckeWeil.Money.payRight _ _ _ qq200 _ qq201)
     (HeckeWeil.Money.weakenEq _ _ qq194) :); have qq203 := (HeckeWeil.Money.stepLT _ _ _ qq202 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq6 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 qq200 _ _ qq6
     (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq196) :); have qq206 := (fun (qq198 : qq41 ≤ 0) => have qq204 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq41 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq41 qq201)
     (@HeckeWeil.Money.payZero 1 _) qq198) (@HeckeWeil.Money.payLe 1 _ _ _ qq6 qq195 (@HeckeWeil.Money.payLeft 1 qq200 _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) (HeckeWeil.Money.payRight _ _ _ qq200 _ qq199) qq197) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq203 qq204) :) :); (HeckeWeil.Money.refuteLe _ _ qq206 :)
   have qq208 := HeckeWeil.Money.NormLemma.ticomm qq40 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq209 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq215 := fun (qq210 : 0 < qq34) (qq211 : 0 ≤ qq33) => have qq214 := (fun (qq212 : qq6 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq211 qq212) qq210 :); (HeckeWeil.Money.refuteLe _ _ qq214 :)
   have qq216 := @Site.X._proof_1 qqi1 V qqi2 w K s
   have qq217 := @dist_nonneg (Site.X s) ((instFlagsF s.L).toWBTCone.toPseudoMetricSpace) (E T p q (dir i - dir j)) (E T p q 0)
   have qq218 := HeckeWeil.Money.stepLL _ _ _ qq217 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ qq33 (@HeckeWeil.Money.NormLemma.rr _) qq143) b)
   have qq220 := HeckeWeil.Money.DB.logPosLe _ _ qq174 (HeckeWeil.Money.weakenEq _ _ qq173)
   have qq224 := HeckeWeil.Money.payLeaf 1733 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq224
   have qq226 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq98 _ qq225)
   let qq227 := HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 qq42
   let qq228 := qq184 + (qq191 + (qq227 + qq182))
   let qq229 := qq98 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117 + qq228
   have qq230 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727997500000000000000000000000000000000000000000000000000000000017014118346046923173168730371588410572800 10000 qq229 (qq166 + qq228) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq228 _ qq226)
   have qq231 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1
   have qq232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq231)
   have qq233 := HeckeWeil.Money.payLeft _ _ _ qq228 _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq232)
   let qq234 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000235883736749594542872811277871701724181299200 1 + qq51
   let qq235 := qq234 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117
   have qq236 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727997500000000000000000000000000000000000000000000000000000000017014118346046923173168730371588410572800 6932 qq229 (qq235 + qq228) 1 qq233
   have qq237 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq230 qq236 HeckeWeil.Money.LogConst.upper
   have qq238 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq239 := HeckeWeil.Money.payRight _ _ _ qq227 _ (HeckeWeil.Money.payRight _ _ _ qq181 _ qq238)
   have qq240 := HeckeWeil.Money.payRight _ _ _ qq184 _ (HeckeWeil.Money.payRight _ _ _ qq191 _ qq239)
   have qq241 := HeckeWeil.Money.payRight _ _ _ qq184 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ _ qq191 qq44 (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ qq46 qq227 qq44
     (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 qq181 qq45 _ qq44 qq186)))
   have qq242 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq243 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq244 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq243
   have qq245 := HeckeWeil.Money.NormLemma.tr _ _ _ qq244 (@HeckeWeil.Money.NormLemma.ti1' _)
   have qq246 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq245
   have qq247 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq246) (HeckeWeil.Money.NormLemma.rr qq40)
   have qq248 := HeckeWeil.Money.Translate.yes _ _ qq247 (Param.t_big u)
   have qq249 := HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) qq248
   have qq250 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq240) (HeckeWeil.Money.payRight _ _ _ qq235 _ qq241) qq249
   let qq251 := qq227 + qq46
   have qq252 := HeckeWeil.Money.payLeft _ _ _ (qq191 + qq251) _
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ _ qq157 qq25
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ qq163 qq23 qq25
     (@HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq25)))
   have qq253 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943555466 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq37
   have qq254 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq253
   let qq255 := HeckeWeil.Money.scale 0 qq25
   let qq256 := qq23 + qq255
   let qq257 := qq256 + qq157
   have qq258 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq254)
   let qq263 := HeckeWeil.Money.scale 0 qq24
   have qq264 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeaf 1 1 qq31)
   let qq265 := HeckeWeil.Money.scale 1 qq32
   let qq266 := HeckeWeil.Money.scale 1 qq33
   let qq267 := qq265 + qq266
   have qq268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq31) _ (HeckeWeil.Money.payLeaf 0 1 qq24)
   have qq269 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq264) (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq268)
   have qq271 := HeckeWeil.Money.payLeft _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 1 1 qq32)
   let qq272 := HeckeWeil.Money.scale 0 qq31 + qq263
   have qq273 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeaf 0 1 qq31)
   let qq274 := HeckeWeil.Money.scale 2 qq32
   let qq275 := qq274 + qq266
   have qq276 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq272 _ qq271) (HeckeWeil.Money.payLeft _ _ _ qq275 _ qq273)
   let qq278 := HeckeWeil.Money.scale 2 qq33
   let qq279 := qq265 + qq278
   have qq280 := HeckeWeil.Money.payLeft _ _ _ qq263 _ (HeckeWeil.Money.payLeaf 0 2 qq31)
   have qq285 := fun (qq259 : qq32 = qq32) (qq260 : qq33 = qq33) (qq261 : 0 < qq31) => have qq270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq269 (@HeckeWeil.Money.payRight 1 qq267 _ _ qq32 (@HeckeWeil.Money.payLeft 1 qq265 _ qq266 qq32
     (@HeckeWeil.Money.payLeaf 1 1 qq32))) (HeckeWeil.Money.flipEq _ _ qq259) :); have qq277 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq276 (@HeckeWeil.Money.payRight 1 qq267 _ qq272 qq33 (@HeckeWeil.Money.payRight 1 qq266 _ qq265 qq33
     (@HeckeWeil.Money.payLeaf 1 1 qq33))) (HeckeWeil.Money.flipEq _ _ qq260) :); have qq281 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 2 (qq272 + qq279)) (HeckeWeil.Money.payLeft _ _ _ qq279 _ qq280) qq261 :);
     have qq284 := (fun (qq262 : qq33 ≤ qq24) => have qq282 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 qq267 qq279 _ qq33 (@HeckeWeil.Money.payRight 1 qq266 qq278 qq265 qq33 (@HeckeWeil.Money.payLeaf 1 1 qq33)))
     (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq268) qq262 :); have qq283 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq270 qq277) (HeckeWeil.Money.stepTL _ _ _ qq281 qq282) :); (HeckeWeil.Money.crash _ qq283 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq284 :)
   have qq286 := HeckeWeil.Money.DB.evenPos _ 10000 (HeckeWeil.Money.DB.evenPos _ 100 qq174)
   have qq287 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq30) qq286
   have qq288 := HeckeWeil.Money.protectCut _ qq285 (HeckeWeil.Money.NormLemma.rr qq32) (HeckeWeil.Money.NormLemma.rr qq33) qq287
   have qq289 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq24) _ _ _ (HeckeWeil.Money.Bridge.right qq33) qq177 qq288
   have qq290 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq252) (HeckeWeil.Money.payRight _ _ _ qq235 _ qq258) qq289
   have qq291 := HeckeWeil.Money.stepTT _ _ _ qq237 (HeckeWeil.Money.stepLT _ _ _ qq250 qq290)
   let qq293 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559949999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887107466 qq37 + HeckeWeil.Money.scale 0 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq294 := HeckeWeil.Money.payRight _ _ _ qq293 _ (HeckeWeil.Money.payLeft _ _ _ qq46 _ qq190)
   have qq295 := HeckeWeil.Money.payRight _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq294)
   let qq296 := qq293 + qq47
   have qq297 := HeckeWeil.Money.payLeft _ _ _ qq296 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq157 _ qq256 qq28 (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ _ qq119 qq28
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090651333 117941868374797271436405638935850862090647867 qq28)))
   have qq301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq195) _ (HeckeWeil.Money.payLeaf 0 1 qq41)
   have qq302 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq41) _ (HeckeWeil.Money.payLeaf 1 1 qq195)
   have qq307 := fun (qq298 : qq195 = qq41) (qq299 : qq195 ≤ qq6) => have qq303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq200 _ qq301) (HeckeWeil.Money.payRight _ _ _ qq200 _ qq302)
     (HeckeWeil.Money.flipEq _ _ qq298) :); have qq306 := (fun (qq300 : qq6 < qq41) => have qq304 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq195 qq6 (HeckeWeil.Money.payRight _ _ _ qq200 _ qq302)
     (@HeckeWeil.Money.payLeft 1 qq200 _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6)) qq299) (@HeckeWeil.Money.payLt 0 _ _ _ qq6 qq41 (@HeckeWeil.Money.payLeft 1 qq200 _ _ qq6 (@HeckeWeil.Money.payLeaf 1 1 qq6))
     (HeckeWeil.Money.payRight _ _ _ qq200 _ qq301) qq300) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq303 qq304) :) :); (HeckeWeil.Money.refuteLt _ _ qq306 :)
   have qq308 := HeckeWeil.Money.DB.logPosLe _ _ qq168 (HeckeWeil.Money.flipEq _ _ qq173)
   have qq309 := HeckeWeil.Money.protectCut _ qq307 (HeckeWeil.Money.DB.rpLog _ _ _ qq208 qq209) qq308
   have qq312 := HeckeWeil.Money.payLeft _ _ _ qq296 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090649600 qq120 _ qq256 qq28 (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090649600 qq29 _ qq119 qq28
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 117941868374797271436405638935850862090649600 qq28)))
   let qq313 := qq52 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 15096559151974050743859921783788910347603150533 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117
   have qq314 := HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 117941868374797271436405638935850862090649600 1
   have qq315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 15096559151974050743859921783788910347603150533 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq314)
   let qq316 := qq256 + (HeckeWeil.Money.scale 235883736749594542872811277871701724181299200 qq28 + qq119) + qq296
   have qq317 := HeckeWeil.Money.payLeft _ _ _ qq316 _ (HeckeWeil.Money.payLeft _ _ _ qq117 _ qq315)
   have qq318 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq313 _ qq312) qq317
   have qq319 := HeckeWeil.Money.payLeaf 1733 15096559151974050743859921783788910347603148800 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq319
   have qq321 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq234 _ qq320)
   let qq322 := qq235 + qq316
   have qq323 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090649600 128 qq322 (qq234 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 15096559151974050743859921783788910347603150533 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117 + qq316) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq316 _ qq321)
   have qq324 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq318 (HeckeWeil.Money.payNeg _ _ _ _ qq323)
   let qq325 := qq256 + qq120
   let qq326 := qq325 + qq296
   let qq327 := qq28 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq328 := HeckeWeil.Money.payScale 346600 340282366920938463463374607431768211456 (qq313 + qq326) qq322 qq327 qq324
   have qq331 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq37
   have qq332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq331
   have qq333 := HeckeWeil.Money.payRight _ _ _ qq325 _ (HeckeWeil.Money.payLeft _ _ _ qq47 _ qq332)
   let qq334 := qq54 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 15096559151974050743859921783788910347603150533 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + qq117
   have qq335 := HeckeWeil.Money.payLeaf 15096559151974050743859921783788910347603150533 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq335
   have qq337 := HeckeWeil.Money.payLeft _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq336)
   let qq338 := qq38 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq47
   let qq339 := qq325 + qq338
   let qq340 := qq54 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq341 := qq340 + qq117
   have qq342 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1 (qq334 + qq339) (qq341 + qq339) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq339 _ qq337)
   have qq343 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq25
   have qq344 := HeckeWeil.Money.payLeft _ _ _ qq120 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq343)
   have qq345 := HeckeWeil.Money.payRight _ _ _ qq341 _ (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq344)
   have qq351 := fun (qq346 : 0 < qq34) (qq347 : 0 ≤ qq6) => have qq350 := (fun (qq348 : qq33 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq348 qq347) qq346 :); (HeckeWeil.Money.refuteLe _ _ qq350 :)
   let qq356 := HeckeWeil.Money.scale 4 qq31
   let qq358 := HeckeWeil.Money.scale 2 qq24
   let qq359 := HeckeWeil.Money.scale 0 qq32 + qq278
   have qq360 := HeckeWeil.Money.payLeft _ _ _ qq359 _ (@HeckeWeil.Money.payLeft 2 qq356 _ qq358 qq31 (@HeckeWeil.Money.payLeaf 4 2 qq31))
   let qq361 := HeckeWeil.Money.scale 6 qq31
   have qq362 := HeckeWeil.Money.payRight _ _ _ qq361 _ (HeckeWeil.Money.payLeaf 2 2 qq24)
   have qq363 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq360 (HeckeWeil.Money.payLeft _ _ _ qq359 _ qq362)
   let qq365 := HeckeWeil.Money.scale 0 qq33
   have qq366 := HeckeWeil.Money.payLeft _ _ _ qq365 _ (HeckeWeil.Money.payLeaf 0 2 qq32)
   let qq367 := HeckeWeil.Money.scale 4 qq24
   have qq368 := HeckeWeil.Money.payRight _ _ _ (qq361 + qq367) _ qq366
   let qq369 := qq274 + qq365
   have qq370 := HeckeWeil.Money.payLeft _ _ _ qq369 _ (@HeckeWeil.Money.payLeft 2 qq361 _ qq367 qq31 (@HeckeWeil.Money.payLeaf 6 2 qq31))
   let qq372 := qq356 + qq367
   have qq373 := HeckeWeil.Money.payScale 1 4 (qq372 + qq369) (HeckeWeil.Money.scale 8 qq31 + qq367 + qq369) qq31 (@HeckeWeil.Money.payLeft 4 _ _ qq369 qq31 (@HeckeWeil.Money.payLeft 4 qq356 _ qq367 qq31
     (@HeckeWeil.Money.payLeaf 4 4 qq31)))
   have qq374 := HeckeWeil.Money.payRight _ _ _ qq274 _ (HeckeWeil.Money.payLeaf 0 1 qq33)
   have qq379 := fun (qq353 : qq32 = qq32) (qq354 : qq33 = qq33) (qq355 : qq356 < qq33) => have qq364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq32 (@HeckeWeil.Money.payLeft 2 _ qq274 qq278 qq32
     (@HeckeWeil.Money.payLeaf 0 2 qq32))) qq363 (HeckeWeil.Money.weakenEq _ _ qq353) :); have qq371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq359 _ qq33 (@HeckeWeil.Money.payRight 2 _ qq278 _ qq33
     (@HeckeWeil.Money.payLeaf 0 2 qq33))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq368 qq370) (HeckeWeil.Money.weakenEq _ _ qq354) :); have qq375 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq373
     (HeckeWeil.Money.payRight _ _ _ qq372 _ qq374) qq355 :); have qq378 := (fun (qq357 : qq358 ≤ qq33) => have qq376 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq24
     (@HeckeWeil.Money.payLeft 2 _ qq372 qq275 qq24 (@HeckeWeil.Money.payRight 2 qq358 qq367 qq356 qq24 (HeckeWeil.Money.payLeaf 2 2 qq24)))) (@HeckeWeil.Money.payRight 1 qq275 _ _ qq33 (@HeckeWeil.Money.payRight 1 qq266 qq278 qq274 qq33
     (@HeckeWeil.Money.payLeaf 1 1 qq33))) qq357 :); have qq377 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq364 qq371) (HeckeWeil.Money.stepTL _ _ _ qq375 qq376) :); (HeckeWeil.Money.crash _ qq377 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq378 :)
   let qq381 := log qq31
   let qq382 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq381
   have qq387 := fun (qq380 : qq382 < qq37) (qq383 : 0 < qq33) => have qq386 := (fun (qq384 : qq33 ≤ qq356) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq33 qq37 (HeckeWeil.Money.Bridge.right qq33) _ qq356 qq382
     (@HeckeWeil.Money.Bridge.dyadic _ qq31 qq381 (@HeckeWeil.Money.Bridge.right qq31) 2) qq383 qq384) qq380 :); (HeckeWeil.Money.refuteLe _ _ qq386 :)
   let qq389 := log qq30
   let qq390 := log (HeckeWeil.Money.NormLemma.qp 1 0) + qq22
   have qq410 := HeckeWeil.Money.payLeaf 0 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 qq6
   have qq411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq410
   have qq412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq411
   let qq413 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 qq10
   let qq414 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq413
   let qq415 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq389
   let qq416 := qq415 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq381
   let qq417 := qq414 + qq416
   let qq418 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq16
   let qq419 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22
   let qq420 := qq418 + qq419
   let qq421 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq25
   let qq422 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq28
   let qq423 := qq421 + qq422
   let qq424 := qq420 + qq423
   let qq425 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq37
   let qq426 := qq425 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq427 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq42
   let qq428 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq44
   let qq429 := qq428 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq430 := qq427 + qq429
   let qq431 := qq426 + qq430
   let qq432 := qq424 + qq431
   have qq433 := HeckeWeil.Money.payLeft _ _ _ qq432 _ (HeckeWeil.Money.payLeft _ _ _ qq417 _ qq412)
   let qq434 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq51 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq435 := HeckeWeil.Money.payScale 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 100 (qq434 + qq417 + qq432)
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 qq6 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq417 + qq432) qq6 qq433
   have qq436 := HeckeWeil.Money.payRight _ _ _ qq434 _
     (@HeckeWeil.Money.payLeft 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq414 _ qq416 qq10
     (@HeckeWeil.Money.payRight 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq413 _ _ qq10
     (@HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq10)))
   have qq438 := HeckeWeil.Money.payLeaf 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 qq10
   have qq439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq438
   have qq440 := HeckeWeil.Money.payRight _ _ _ qq434 _ (HeckeWeil.Money.payLeft _ _ _ qq416 _ qq439)
   let qq441 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq10
   have qq442 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 10000 (qq434 + (qq441 + qq416) + qq432)
     (qq434 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 170090141105431090962167797524769340496281599999999999999999999999999999999999999999999999999999998496015347106268773007042927302682555916539133952 qq10 + qq416) + qq432) qq10
     (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq440)
   have qq443 := HeckeWeil.Money.payRight _ _ _ qq434 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq416 _ qq441 qq389
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq415 _ _ qq389
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq389)))
   have qq445 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq381
   have qq446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq389) _ qq445
   have qq447 := HeckeWeil.Money.payRight _ _ _ qq434 _ (HeckeWeil.Money.payRight _ _ _ qq441 _ qq446)
   have qq448 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq389
   let qq449 := HeckeWeil.Money.scale 0 qq381
   have qq450 := HeckeWeil.Money.payRight _ _ _ qq441 _ (HeckeWeil.Money.payLeft _ _ _ qq449 _ qq448)
   have qq451 := HeckeWeil.Money.payLeft _ _ _ qq432 _ (HeckeWeil.Money.payRight _ _ _ qq434 _ qq450)
   have qq453 := HeckeWeil.Money.payLeft _ _ _ qq431 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq420 qq423 qq16
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq418 qq419 qq16
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq16)))
   let qq454 := qq415 + qq449
   let qq455 := qq434 + (qq441 + qq454)
   have qq456 := HeckeWeil.Money.payLeaf 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999548669204893348636493060796429733686881026048 qq10
   have qq457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq456
   have qq458 := HeckeWeil.Money.payRight _ _ _ qq434 _ (HeckeWeil.Money.payLeft _ _ _ qq454 _ qq457)
   let qq459 := HeckeWeil.Money.scale 0 qq16
   let qq460 := qq459 + qq419 + qq423 + qq431
   let qq461 := qq414 + qq454
   let qq462 := qq434 + qq461
   have qq463 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 6 (qq455 + qq460) (qq462 + qq460) qq10
     (HeckeWeil.Money.payLeft _ _ _ qq460 _ qq458)
   have qq466 := HeckeWeil.Money.payLeft _ _ _ qq431 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq420 _ qq423 qq22
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq419 _ qq418 qq22
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22)))
   have qq468 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq469 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq468)
   let qq470 := qq418 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq22 + qq423
   let qq471 := qq470 + qq431
   have qq472 := HeckeWeil.Money.payLeft _ _ _ qq471 _ (HeckeWeil.Money.payLeft _ _ _ qq461 _ qq469)
   let qq473 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq51
   let qq474 := qq473 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq475 := qq474 + qq461
   let qq476 := qq475 + qq471
   have qq477 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq476 (qq462 + qq471) 1 qq472
   have qq478 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq479 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq478
   have qq480 := HeckeWeil.Money.payLeft _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq473 _ qq479)
   have qq481 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq476 (qq473 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq461 + qq471) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ qq471 _ qq480)
   have qq483 := HeckeWeil.Money.payRight _ _ _ qq426 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq429 _ qq427 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq428 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have qq484 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payRight _ _ _ qq470 _ qq483)
   have qq486 := HeckeWeil.Money.payRight _ _ _ qq474 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq414 _ qq454 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq413 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let qq487 := qq426 + (qq427 + (qq428 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have qq488 := HeckeWeil.Money.payLeft _ _ _ (qq470 + qq487) _ qq486
   have qq490 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq491 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq490
   let qq492 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq413
   let qq493 := qq492 + qq454
   have qq494 := HeckeWeil.Money.payLeft _ _ _ qq493 _ (HeckeWeil.Money.payRight _ _ _ qq473 _ qq491)
   have qq495 := HeckeWeil.Money.payLeft _ _ _ (qq424 + qq487) _ qq494
   have qq496 := HeckeWeil.Money.payLeft _ _ _ qq487 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq420 _ qq423 qq22
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq419 _ qq418 qq22
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22)))
   have qq497 := HeckeWeil.Money.payRight _ _ _ (qq474 + qq493) _ qq496
   have qq498 := HeckeWeil.Money.payLeft _ _ _ qq487 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq423 _ qq420 qq25
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq421 _ qq422 qq25
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq25)))
   let qq499 := qq473 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq493
   have qq503 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq504 := qq181 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq505 := HeckeWeil.Money.payLeft _ _ _ (qq427 + qq504) _ (HeckeWeil.Money.payRight _ _ _ qq425 _ qq503)
   let qq506 := qq420 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq25 + qq422)
   have qq507 := HeckeWeil.Money.payRight _ _ _ qq499 _ (HeckeWeil.Money.payRight _ _ _ qq506 _ qq505)
   have qq508 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq44
   have qq509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq508
   have qq510 := HeckeWeil.Money.payRight _ _ _ qq426 _ (HeckeWeil.Money.payRight _ _ _ qq427 _ qq509)
   have qq511 := HeckeWeil.Money.payRight _ _ _ qq499 _ (HeckeWeil.Money.payRight _ _ _ qq506 _ qq510)
   have qq512 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq42
   let qq513 := qq425 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq514 := HeckeWeil.Money.payRight _ _ _ qq513 _ (HeckeWeil.Money.payLeft _ _ _ qq504 _ qq512)
   have qq515 := HeckeWeil.Money.payRight _ _ _ qq499 _ (HeckeWeil.Money.payRight _ _ _ qq506 _ qq514)
   have qq517 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq517
   have qq519 := HeckeWeil.Money.payLeft _ _ _ qq493 _ (HeckeWeil.Money.payRight _ _ _ qq473 _ qq518)
   let qq520 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq42
   let qq521 := qq506 + (qq513 + (qq520 + qq504))
   let qq522 := qq473 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq493 + qq521
   have qq523 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq522 (qq499 + qq521) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq521 _ qq519)
   have qq524 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have qq525 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq524)
   have qq526 := HeckeWeil.Money.payLeft _ _ _ qq521 _ (HeckeWeil.Money.payLeft _ _ _ qq493 _ qq525)
   let qq527 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq51 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq493
   have qq528 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq522 (qq527 + qq521) 1 qq526
   have qq530 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq531 := HeckeWeil.Money.payRight _ _ _ qq520 _ (HeckeWeil.Money.payRight _ _ _ qq181 _ qq530)
   have qq532 := HeckeWeil.Money.payRight _ _ _ qq506 _ (HeckeWeil.Money.payRight _ _ _ qq513 _ qq531)
   have qq533 := HeckeWeil.Money.payRight _ _ _ qq506 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq513 qq44 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq429 qq520 qq44
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq181 qq428 _ qq44 qq508)))
   have qq535 := HeckeWeil.Money.payLeaf 0 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 qq6
   have qq536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ qq535
   have qq537 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq536
   let qq538 := qq520 + qq429
   have qq539 := HeckeWeil.Money.payLeft _ _ _ (qq506 + (qq513 + qq538)) _ (HeckeWeil.Money.payLeft _ _ _ qq493 _ qq537)
   have qq542 := HeckeWeil.Money.payRight _ _ _ qq506 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq513 qq538 qq37
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq425 _ qq37
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq37)))
   let qq543 := HeckeWeil.Money.scale 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 qq6
   let qq544 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq543
   let qq545 := qq544 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq493
   have qq546 := HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq546
   have qq548 := HeckeWeil.Money.payLeft _ _ _ qq493 _ (HeckeWeil.Money.payRight _ _ _ qq544 _ qq547)
   let qq549 := HeckeWeil.Money.scale 0 qq37
   let qq550 := qq549 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq538
   let qq551 := qq506 + qq550
   let qq552 := qq544 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq553 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 2 (qq545 + qq551) (qq552 + qq493 + qq551) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq551 _ qq548)
   have qq554 := HeckeWeil.Money.payLeft _ _ _ qq551 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq493 _ qq552 qq381
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq454 qq416 qq492 qq381
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq449 _ qq415 qq381 qq445)))
   have qq556 := HeckeWeil.Money.payLeft _ _ _ qq550 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq423 _ qq420 qq25
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq421 _ qq422 qq25
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq25)))
   let qq557 := qq552 + (qq492 + qq416)
   have qq558 := HeckeWeil.Money.payRight _ _ _ qq424 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq513 qq538 qq37
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq549 qq425 _ qq37
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq37)))
   have qq560 := HeckeWeil.Money.payRight _ _ _ qq557 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq424 qq42 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq430 qq538 qq513 qq42
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq427 qq520 qq429 qq42 qq512)))
   let qq561 := qq513 + qq430
   have qq562 := HeckeWeil.Money.payLeft _ _ _ qq561 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq423 _ qq420 qq28 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq422 _ qq421 qq28
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq28)))
   have qq564 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have qq565 := HeckeWeil.Money.payLeft _ _ _ qq416 _ (HeckeWeil.Money.payLeft _ _ _ qq413 _ qq564)
   let qq566 := qq420 + (qq421 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq28)
   let qq567 := qq566 + qq561
   have qq568 := HeckeWeil.Money.payLeft _ _ _ qq567 _ (HeckeWeil.Money.payRight _ _ _ qq552 _ qq565)
   have qq569 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 589709341873986357182028194679254310453248 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq570 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq569
   have qq571 := HeckeWeil.Money.payLeft _ _ _ qq417 _ (HeckeWeil.Money.payRight _ _ _ qq544 _ qq570)
   let qq572 := qq544 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850146110972990198521535627004590483270795264
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq417
   have qq573 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 (qq552 + qq417 + qq567) (qq572 + qq567) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq567 _ qq571)
   have qq574 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq573 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq567 _ qq572 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq561 qq431 qq566 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq513 qq426 qq430 _ (HeckeWeil.Money.payRight _ _ _ qq425 _ qq503))))
   have qq575 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq579 := HeckeWeil.Money.payLeft _ _ _ qq431 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq423 _ qq420 qq28 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq422 _ qq421 qq28
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq28)))
   let qq580 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq543 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq417
   have qq581 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have qq582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq581)
   let qq583 := qq566 + qq431
   have qq584 := HeckeWeil.Money.payLeft _ _ _ qq583 _ (HeckeWeil.Money.payLeft _ _ _ qq417 _ qq582)
   have qq585 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq580 _ qq579) qq584
   have qq586 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850146110972990198521535627004590483270795264 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq586
   have qq588 := HeckeWeil.Money.payLeft _ _ _ qq417 _ (HeckeWeil.Money.payRight _ _ _ qq544 _ qq587)
   let qq589 := qq572 + qq583
   have qq590 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq589 (qq544 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq417 + qq583) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq583 _ qq588)
   have qq591 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq585 (HeckeWeil.Money.payNeg _ _ _ _ qq590)
   have qq592 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq580 + qq432) qq589 qq327 qq591
   have qq593 := HeckeWeil.Money.payLeaf 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 1733 qq6
   have qq594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq593
   have qq595 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq594
   have qq596 := HeckeWeil.Money.payLeft _ _ _ qq432 _ (HeckeWeil.Money.payLeft _ _ _ qq417 _ qq595)
   have qq602 := fun (qq388 : qq10 = HeckeWeil.Money.scale 100 qq6 → qq389 = HeckeWeil.Money.scale 10000 qq10 → qq381 = -qq389 → qq16 = HeckeWeil.Money.scale 6 qq10 → qq22 = -qq16 → qq25 = qq390 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) → 0 < qq6 → qq37 ≤ qq382 → qq25 < qq37 → 1 < HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq391 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq327 ≤ qq6)
     (qq392 : qq42 ≤ qq28) (qq393 : qq25 < qq37) (qq394 : qq42 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq44) (qq395 : qq25 = qq390) (qq396 : 0 < qq6) (qq397 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq44) (qq398 : HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq399 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq400 : log 1 = 0) (qq401 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq402 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq403 : qq22 = -qq16) (qq404 : qq16 = HeckeWeil.Money.scale 6 qq10) (qq405 : qq381 = -qq389) (qq406 : qq389 = HeckeWeil.Money.scale 10000 qq10) (qq407 : qq10 = HeckeWeil.Money.scale 100 qq6) (qq408 : @LT.lt ℝ _ 0 1) =>
     have qq437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq435 (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq436) (HeckeWeil.Money.flipEq _ _ qq407) :); have qq444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq442
     (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq443) (@HeckeWeil.Money.flipEq qq389 _ qq406) :); have qq452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq432 _ qq447) (HeckeWeil.Money.payNeg _ _ _ _ qq451)
     (@HeckeWeil.Money.weakenEq qq381 _ qq405) :); have qq464 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq455 _ qq453) qq463 (HeckeWeil.Money.weakenEq _ _ qq404) :); have qq465 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq437 qq444) (HeckeWeil.Money.stepLL _ _ _ qq452 qq464) :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ qq16
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq460 qq432 qq462 qq16 qq453))
     (HeckeWeil.Money.payRight _ _ _ qq462 _ qq466) (@HeckeWeil.Money.flipEq qq22 _ qq403) :); have qq482 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq477 qq481 (@HeckeWeil.Money.flipEq _ _ qq402) :);
     have qq485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq471 _ qq480) qq484 (@HeckeWeil.Money.flipEq _ _ qq401) :); have qq489 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) qq488 (HeckeWeil.Money.flipEq _ _ qq400) :); have qq500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq495 qq497)
     (HeckeWeil.Money.payRight _ _ _ qq499 _ qq498) (HeckeWeil.Money.flipEq _ _ qq395) :); have qq501 := (HeckeWeil.Money.stepLL _ _ _ qq485 (HeckeWeil.Money.stepLL _ _ _ qq489 qq500) :); have qq502 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq467 qq482) qq501 :); have qq516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq507 qq511) qq515 (@HeckeWeil.Money.flipEq qq42 _ qq394) :);
     have qq529 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq523 qq528 qq398 :); have qq534 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq527 _ qq532) (HeckeWeil.Money.payRight _ _ _ qq527 _ qq533) qq397 :);
     have qq540 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 _) qq539 qq396 :);
     have qq541 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq516 qq529) (HeckeWeil.Money.stepLT _ _ _ qq534 qq540) :); have qq559 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq557 _ qq556)
     (HeckeWeil.Money.payRight _ _ _ qq557 _ qq558) qq393 :); have qq563 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq560 (HeckeWeil.Money.payRight _ _ _ qq557 _ qq562) qq392 :);
     have qq597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq592 qq596 qq391 :); have qq601 := (fun (qq409 : qq37 ≤ qq382) => have qq555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq545 _ qq542)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq553 qq554) qq409 :); have qq576 := (qq388 qq407 qq406 qq405 qq404 qq403 qq395 qq399 qq396 qq409 qq393 :); have qq577 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _
     (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq575 1) qq408 qq576 :); have qq578 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq568 qq574 qq577 :);
     have qq598 := (HeckeWeil.Money.stepLT _ _ _ qq563 (HeckeWeil.Money.stepTL _ _ _ qq578 qq597) :); have qq599 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq555 qq559) qq598 :);
     have qq600 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq465 qq502) (HeckeWeil.Money.stepTT _ _ _ qq541 qq599) :); (HeckeWeil.Money.crash _ qq600 :) :); (HeckeWeil.Money.refuteLe _ _ qq601 :)
   have qq614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 3859682800 qq6)
   let qq615 := HeckeWeil.Money.scale 3862 qq389
   let qq616 := HeckeWeil.Money.scale 38620000 qq10 + qq615
   let qq617 := HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq616
   let qq618 := HeckeWeil.Money.scale 3862 qq16
   let qq619 := HeckeWeil.Money.scale 3862 qq381 + qq618
   let qq620 := HeckeWeil.Money.scale 3862 qq22
   let qq621 := HeckeWeil.Money.scale 3862 qq25
   let qq622 := HeckeWeil.Money.scale 3862 qq37
   let qq623 := qq621 + qq622
   let qq624 := qq620 + qq623
   let qq625 := qq619 + qq624
   have qq626 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq614)
   let qq627 := HeckeWeil.Money.scale 6931 1 + qq51
   let qq628 := qq627 + qq617
   have qq629 := HeckeWeil.Money.payScale 38596828 100 (qq628 + qq625) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 3859682800 qq6 + qq617 + qq625) qq6 qq626
   have qq630 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 38596828 _ _ qq615 qq10 (@HeckeWeil.Money.payLeaf 38620000 38596828 qq10))
   have qq631 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq627 _ qq630)
   have qq633 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 38620000 _ _ qq615 qq10 (@HeckeWeil.Money.payLeaf 38596828 38620000 qq10))
   have qq634 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq627 _ qq633)
   let qq635 := HeckeWeil.Money.scale 38596828 qq10
   let qq636 := qq627 + (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq635 + qq615))
   have qq637 := HeckeWeil.Money.payScale 3862 10000 (qq636 + qq625) (qq627 + (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 77216828 qq10 + qq615)) + qq625) qq10 qq634
   have qq638 := HeckeWeil.Money.payRight _ _ _ qq635 _ (HeckeWeil.Money.payLeaf 3862 3862 qq389)
   have qq639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq638
   have qq640 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (HeckeWeil.Money.payRight _ _ _ qq627 _ qq639)
   have qq642 := HeckeWeil.Money.payRight _ _ _ (qq627 + (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq635 + HeckeWeil.Money.scale 7724 qq389))) _ (@HeckeWeil.Money.payLeft 3862 _ qq619 qq624 qq381
     (@HeckeWeil.Money.payLeft 3862 qq449 _ qq618 qq381 (@HeckeWeil.Money.payLeaf 0 3862 qq381)))
   have qq644 := HeckeWeil.Money.payRight _ _ _ qq636 _ (@HeckeWeil.Money.payLeft 3862 _ _ qq624 qq16 (@HeckeWeil.Money.payRight 3862 qq459 qq618 qq449 qq16 (@HeckeWeil.Money.payLeaf 0 3862 qq16)))
   have qq645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 23172 qq635 _ qq615 qq10 (@HeckeWeil.Money.payLeaf 38596828 23172 qq10))
   let qq646 := qq449 + qq459 + qq624
   have qq647 := HeckeWeil.Money.payLeft _ _ _ qq646 _ (HeckeWeil.Money.payRight _ _ _ qq627 _ qq645)
   have qq648 := HeckeWeil.Money.payScale 3862 6 (qq636 + qq646) (qq628 + qq646) qq10 qq647
   have qq650 := HeckeWeil.Money.payRight _ _ _ qq628 _ (@HeckeWeil.Money.payLeft 3862 _ _ qq624 qq16 (@HeckeWeil.Money.payRight 3862 qq459 qq618 qq449 qq16 (@HeckeWeil.Money.payLeaf 0 3862 qq16)))
   have qq651 := HeckeWeil.Money.payLeft _ _ _ qq623 _ (HeckeWeil.Money.payLeaf 3862 3862 qq22)
   let qq652 := qq449 + qq618
   have qq653 := HeckeWeil.Money.payRight _ _ _ qq628 _ (HeckeWeil.Money.payRight _ _ _ qq652 _ qq651)
   have qq657 := HeckeWeil.Money.payLeft _ _ _ (qq652 + qq624) _ (@HeckeWeil.Money.payRight 3862 _ qq617 qq627 _ (@HeckeWeil.Money.payLeft 3862 _ _ qq616 _ (@HeckeWeil.Money.payLeaf 13862 3862 _)))
   have qq658 := HeckeWeil.Money.payRight _ _ _ qq652 _ (@HeckeWeil.Money.payRight 3862 qq623 _ qq620 qq25 (@HeckeWeil.Money.payLeft 3862 qq621 _ qq622 qq25 (@HeckeWeil.Money.payLeaf 3862 3862 qq25)))
   let qq659 := HeckeWeil.Money.scale 13862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq616
   let qq660 := qq627 + qq659
   let qq662 := HeckeWeil.Money.scale 7724 qq25
   let qq663 := qq652 + (qq620 + (qq662 + qq622))
   have qq664 := HeckeWeil.Money.payLeft _ _ _ qq663 _ (@HeckeWeil.Money.payLeft 6931 _ qq627 qq659 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq51 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let qq665 := HeckeWeil.Money.scale 0 1 + qq51
   let qq666 := qq665 + qq659 + qq663
   have qq667 := HeckeWeil.Money.payScale 1 6931 qq666 (qq660 + qq663) 1 qq664
   have qq668 := HeckeWeil.Money.payLeft _ _ _ qq663 _ (@HeckeWeil.Money.payRight 10000 qq659 _ qq665 _ (@HeckeWeil.Money.payLeft 10000 _ _ qq616 _ (@HeckeWeil.Money.payLeaf 13862 10000 _)))
   let qq669 := HeckeWeil.Money.scale 23862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq616
   have qq670 := HeckeWeil.Money.payScale 1 10000 qq666 (qq665 + qq669 + qq663) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq668
   have qq674 := HeckeWeil.Money.payRight _ _ _ qq652 _ (@HeckeWeil.Money.payRight 3862 _ _ qq620 qq37 (@HeckeWeil.Money.payRight 3862 qq549 qq622 qq662 qq37 (@HeckeWeil.Money.payLeaf 0 3862 qq37)))
   let qq675 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 3859682800 qq6
   let qq676 := qq675 + qq669
   let qq677 := qq620 + (qq662 + qq549)
   let qq678 := qq652 + qq677
   have qq679 := HeckeWeil.Money.payLeft _ _ _ qq678 _ (@HeckeWeil.Money.payRight 7724 qq669 _ qq675 _ (@HeckeWeil.Money.payLeft 7724 _ _ qq616 _ (@HeckeWeil.Money.payLeaf 23862 7724 _)))
   let qq680 := qq675 + (HeckeWeil.Money.scale 31586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq616)
   have qq681 := HeckeWeil.Money.payScale 3862 2 (qq676 + qq678) (qq680 + qq678) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq679
   have qq682 := HeckeWeil.Money.payLeft _ _ _ qq677 _ (@HeckeWeil.Money.payLeft 3862 qq449 _ qq618 qq381 (@HeckeWeil.Money.payLeaf 0 3862 qq381))
   have qq683 := HeckeWeil.Money.payRight 3862 qq678 (qq619 + qq677) qq680 qq381 qq682
   have qq685 := HeckeWeil.Money.payRight _ _ _ qq619 _ (@HeckeWeil.Money.payRight 3862 _ _ qq620 qq25 (@HeckeWeil.Money.payLeft 3862 qq621 qq662 qq549 qq25 (@HeckeWeil.Money.payLeaf 3862 3862 qq25)))
   have qq686 := HeckeWeil.Money.payRight _ _ _ qq621 _ (HeckeWeil.Money.payLeaf 0 3862 qq37)
   have qq687 := HeckeWeil.Money.payRight 3862 (qq621 + qq549) qq623 qq620 qq37 qq686
   have qq688 := HeckeWeil.Money.payRight _ _ _ qq680 _ (HeckeWeil.Money.payRight _ _ _ qq619 _ qq687)
   have qq690 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (@HeckeWeil.Money.payRight 13862 qq617 _ qq675 _ (@HeckeWeil.Money.payLeft 13862 _ _ qq616 _ (@HeckeWeil.Money.payLeaf 17724 13862 _)))
   have qq691 := HeckeWeil.Money.payScale 6931 2 (qq675 + qq617 + qq625) (qq680 + qq625) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq690
   have qq692 := HeckeWeil.Money.payLeft _ _ _ qq625 _ (@HeckeWeil.Money.payLeft 6931 qq675 _ qq617 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have qq697 := fun (qq603 : qq10 = HeckeWeil.Money.scale 100 qq6) (qq604 : qq389 = HeckeWeil.Money.scale 10000 qq10) (qq605 : qq381 = -qq389) (qq606 : qq16 = HeckeWeil.Money.scale 6 qq10) (qq607 : qq22 = -qq16) (qq608 : qq25 = qq390)
     (qq609 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq610 : 0 < qq6) (qq611 : qq37 ≤ qq382) (qq612 : qq25 < qq37) =>
     have qq632 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq629 qq631 (HeckeWeil.Money.flipEq _ _ qq603) :); have qq641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq637 qq640 (@HeckeWeil.Money.flipEq qq389 _ qq604) :);
     have qq643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq642 (@HeckeWeil.Money.payNeg 3862 _ _ qq389 (@HeckeWeil.Money.payLeft 3862 qq636 _ _ qq389 (HeckeWeil.Money.payRight _ _ _ qq627 _ qq639)))
     (@HeckeWeil.Money.weakenEq qq381 _ qq605) :); have qq649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq644 qq648 (HeckeWeil.Money.weakenEq _ _ qq606) :); have qq654 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payNeg _ _ _ _ qq650) qq653 (@HeckeWeil.Money.flipEq qq22 _ qq607) :); have qq655 := (HeckeWeil.Money.stepLL _ _ _ qq643 (HeckeWeil.Money.stepLL _ _ _ qq649 qq654) :); have qq656 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq632 qq641) qq655 :); have qq661 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq657 qq653) (HeckeWeil.Money.payRight _ _ _ qq660 _ qq658)
     (HeckeWeil.Money.flipEq _ _ qq608) :); have qq671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq667 qq670 qq609 :); have qq672 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3859682800 _)
     (@HeckeWeil.Money.payLeft 3859682800 _ _ qq663 qq6 (@HeckeWeil.Money.payLeft 3859682800 qq665 _ qq669 qq6 (@HeckeWeil.Money.payRight 3859682800 qq51 _ _ qq6 (HeckeWeil.Money.payLeaf 0 3859682800 qq6)))) qq610 :);
     have qq673 := (HeckeWeil.Money.stepLT _ _ _ qq661 (HeckeWeil.Money.stepTT _ _ _ qq671 qq672) :); have qq684 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq676 _ qq674)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq681 qq683) qq611 :); have qq689 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq680 _ qq685) qq688 qq612 :); have qq696 := (fun (qq613 : HeckeWeil.Money.scale 2 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have qq693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq691 qq692 qq613 :); have qq694 := (HeckeWeil.Money.stepLT _ _ _ qq684 (HeckeWeil.Money.stepTL _ _ _ qq689 qq693) :);
     have qq695 := (HeckeWeil.Money.stepLT _ _ _ qq656 (HeckeWeil.Money.stepTT _ _ _ qq673 qq694) :); (HeckeWeil.Money.crash _ qq695 :) :); (HeckeWeil.Money.refuteLe _ _ qq696 :)
   have qq698 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq703 := HeckeWeil.Money.payRight _ _ _ qq340 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 qq11 _ qq79 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ _ _ _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 _)))
   let qq704 := qq27 + qq120
   let qq705 := qq704 + qq338
   have qq706 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266 235883736749594542872811277871701724181295734 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq706
   have qq708 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq707)
   let qq709 := qq55 + qq81
   have qq710 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 2 (qq340 + qq81 + qq705) (qq709 + qq705) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq705 _ qq708)
   have qq711 := HeckeWeil.Money.payRight _ _ _ qq704 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ qq39 qq47 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ _ qq38 _ qq180))
   have qq712 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq710 (HeckeWeil.Money.payRight _ _ _ qq709 _ qq711)
   let qq717 := HeckeWeil.Money.scale 17724 qq37
   let qq718 := HeckeWeil.Money.scale 17724 qq25 + qq717
   let qq719 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq718
   have qq720 := HeckeWeil.Money.payScale 1 6931 qq719 (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq718) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have qq721 := HeckeWeil.Money.payScale 1 10000 qq719 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq718) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 10000 _ _ qq718 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
   have qq723 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 17724 qq255 _ qq717 qq25 (@HeckeWeil.Money.payLeaf 0 17724 qq25))
   have qq724 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 17724 qq717 _ qq255 qq37
     (@HeckeWeil.Money.payLeaf 17724 17724 qq37))
   let qq726 := qq255 + qq717
   have qq727 := HeckeWeil.Money.payScale 17724 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq726) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq726) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 37724 17724 _)))
   have qq728 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq727 (@HeckeWeil.Money.payRight 17724 qq726 qq718 _ qq25 (@HeckeWeil.Money.payLeft 17724 qq255 _ qq717 qq25 (@HeckeWeil.Money.payLeaf 0 17724 qq25)))
   have qq730 := HeckeWeil.Money.payScale 6931 4 qq719 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq718) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 27724 _ _ qq718 _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 27724 _)))
   have qq734 := fun (qq713 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq714 : qq25 < qq37) (qq715 : qq37 < HeckeWeil.Money.scale 1 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq25) => have qq722 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq720 qq721 qq713 :); have qq725 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq723 qq724 qq714 :);
     have qq729 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq724 qq728 qq715 :); have qq733 := (fun (qq716 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq731 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq730
     (@HeckeWeil.Money.payLeft 6931 _ _ qq718 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _))) qq716 :); have qq732 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq722 qq725)
     (HeckeWeil.Money.stepTT _ _ _ qq729 qq731) :); (HeckeWeil.Money.crash _ qq732 :) :); (HeckeWeil.Money.refuteLt _ _ qq733 :)
   have qq738 := HeckeWeil.Money.payRight _ _ _ qq11 _ (@HeckeWeil.Money.payRight 1733 qq18 _ qq13 _ (@HeckeWeil.Money.payLeft 1733 _ qq78 qq17 _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   have qq739 := HeckeWeil.Money.payLeft _ _ _ (qq704 + qq48) _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq738)
   have qq740 := HeckeWeil.Money.payRight _ _ _ qq27 _ (@HeckeWeil.Money.payRight 1733 qq119 _ qq29 qq35 (@HeckeWeil.Money.payLeaf 0 1733 qq35))
   have qq741 := HeckeWeil.Money.payRight _ _ _ qq56 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq740)
   have qq742 := HeckeWeil.Money.DB.evenPos _ 4 (HeckeWeil.Money.DB.evenPos _ 100 qq174)
   have qq743 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq12) qq742
   have qq748 := fun (qq1 : ¬qq4 ≤ 1 / Param.P u ^ 4) => have qq151 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq150 qq1) :); have qq152 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.stepLT _ _ _ qq127 qq151) :); have qq153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq116) qq126 (HeckeWeil.Money.weakenEq _ _ qq152) :);
     have qq154 := (HeckeWeil.Money.stepLL _ _ _ qq110 (HeckeWeil.Money.stepLL _ _ _ qq115 qq153) :); have qq155 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq90 qq107) qq154 :);
     have qq156 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq71 qq87) qq155 :); have qq219 := (HeckeWeil.Money.protectCut _ qq215 (HeckeWeil.Money.stepLT _ _ _ qq127 qq151) qq218 :);
     have qq221 := (HeckeWeil.Money.protectCut _ qq207 (HeckeWeil.Money.DB.rpLog _ _ _ qq208 qq209) qq219 qq220 :); have qq222 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq221) :);
     have qq223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq185 qq189) qq193 qq222 :); have qq292 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq179 qq223) qq291 :);
     have qq310 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq41) _ _ _ (HeckeWeil.Money.Bridge.right qq6) qq221 qq309 :); have qq311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq295
     (HeckeWeil.Money.payRight _ _ _ qq235 _ qq297) qq310 :); have qq329 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq6) 128 qq219 :); have qq330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq328
     (@HeckeWeil.Money.payLeft 346600 qq313 _ qq326 qq6 (@HeckeWeil.Money.payLeft 346600 _ _ qq117 qq6 (@HeckeWeil.Money.payLeft 346600 qq52 qq54 _ qq6 qq7))) qq329 :); have qq352 := (HeckeWeil.Money.protectCut _ qq351
     (HeckeWeil.Money.stepLT _ _ _ qq127 qq151) (HeckeWeil.Money.relax _ _ qq219) :); have qq699 := (HeckeWeil.Money.protectCut _ qq602 (HeckeWeil.Money.protectCut _ qq697) qq329 qq310 qq289 (HeckeWeil.Money.DB.mulLogP _ _ qq221)
     (HeckeWeil.Money.DB.mulLogP _ _ qq177) qq219 qq249 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) qq698 (log_inv qq15) (HeckeWeil.Money.DB.powLog qq9 6) (log_inv qq30)
     (HeckeWeil.Money.DB.powLog qq9 10000) (HeckeWeil.Money.DB.powLog qq5 100) HeckeWeil.Money.DB.onePos :); have qq700 := (HeckeWeil.Money.protectCut _ qq379 (HeckeWeil.Money.NormLemma.rr qq32) (HeckeWeil.Money.NormLemma.rr qq33)
     (HeckeWeil.Money.protectCut _ qq387 qq699 qq352) :); have qq701 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq33) _ qq358 _ (@HeckeWeil.Money.Bridge.dyadic _ qq24 qq25
     (HeckeWeil.Money.Bridge.right qq24) 1) qq352 qq700 :); have qq702 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq334 _ qq333) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq342 qq345) qq701 :);
     have qq735 := (HeckeWeil.Money.protectCut _ qq734 HeckeWeil.Money.LogConst.lower qq289 qq701 :); have qq736 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq575 2) HeckeWeil.Money.DB.onePos qq735 :); have qq737 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq705 _ qq703) qq712 qq736 :);
     have qq744 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq739 qq741 (HeckeWeil.Money.DB.logPosLt _ _ qq743 qq151) :); have qq745 := (HeckeWeil.Money.stepTT _ _ _ qq702 (HeckeWeil.Money.stepLT _ _ _ qq737 qq744) :);
     have qq746 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq311 qq330) qq745 :); have qq747 := (HeckeWeil.Money.stepLT _ _ _ qq156 (HeckeWeil.Money.stepTT _ _ _ qq292 qq746) :); (HeckeWeil.Money.crash _ qq747 :)
   exact Classical.byContradiction qq748)

end OAI.NumberTheory.ShaFiniteness.Edge
