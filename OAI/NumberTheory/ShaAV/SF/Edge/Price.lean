-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Edge.Interface
public import OAI.NumberTheory.ShaAV.SF.Edge.Shift
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
import OAI.NumberTheory.ShaFiniteness.Edge.Price

/- Modified from ShaFiniteness.Edge.Price; see also credits in ShaFiniteness. -/

/-!
# Priced rays and approximate gate covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR Ops Real

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketV u) (q : V → Key u)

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
      (p.balanced_tag ..) (hg (q v) e)) u.base.ratio_pos.le).trans ?_
    rw [s.normalized, ← ParamV.g]
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq3 := Param.ratio u.base * (100 * √(1) * ParamV.g u * √√(1 / ParamV.P u ^ 59000))
     let qq4 := ParamV.P u ^ 10000
     let qq5 := log qq4
     let qq6 := log qq4⁻¹
     let qq7 := HeckeWeil.Money.scale 20480000 qq6
     have qq8 := HeckeWeil.Money.payLeft _ _ _ qq7 _ (HeckeWeil.Money.payLeaf 0 20480000 qq5)
     have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1)) _ qq8
     let qq10 : ℝ := Nat.cast (Param.r u.base)
     let qq11 := log qq10
     let qq12 := HeckeWeil.Money.scale 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 1 + HeckeWeil.Money.scale 9728000000000 qq11
     let qq13 := log (ParamV.P u)
     let qq14 := HeckeWeil.Money.scale 302080000000 qq13 + HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq15 := qq12 + qq14
     let qq16 := ParamV.P u ^ 59000
     let qq17 := log qq16
     let qq18 := qq16⁻¹
     let qq19 := log qq18
     let qq20 := HeckeWeil.Money.scale 5120000 qq17 + HeckeWeil.Money.scale 5120000 qq19
     let qq21 := √qq18
     let qq22 := log qq21
     let qq23 := HeckeWeil.Money.scale 10240000 qq22
     let qq24 := √qq21
     let qq25 := log qq24
     let qq26 := qq23 + HeckeWeil.Money.scale 20480000 qq25
     let qq27 := qq20 + qq26
     let qq28 := log qq11
     let qq29 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043968010240000 qq28
     let qq30 := HeckeWeil.Money.scale 20480000 (log √(1)) + qq29
     let qq31 := √qq11
     let qq32 := log qq31
     let qq33 := qq31⁻¹
     let qq34 := log qq33
     let qq35 := HeckeWeil.Money.scale 20480000 qq34
     let qq36 := HeckeWeil.Money.scale 20480000 qq32 + qq35
     let qq37 := qq30 + qq36
     let qq38 := qq27 + qq37
     have qq39 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq15 _ qq9)
     let qq40 := √(1) * qq33
     let qq41 := log qq40
     let qq42 := HeckeWeil.Money.scale 20480000 qq41
     let qq43 := ParamV.g u * qq40
     let qq44 := log qq43
     let qq45 := HeckeWeil.Money.scale 20480000 qq44
     let qq46 := qq42 + qq45
     let qq47 := qq24 * qq43
     let qq48 := log qq47
     let qq49 := HeckeWeil.Money.scale 20480000 qq48
     let qq50 := HeckeWeil.Money.scale 20480000 (log (ParamV.g u)) + qq49
     let qq51 := qq46 + qq50
     let qq52 := HeckeWeil.Money.NormLemma.qp 99 0 * qq47
     let qq53 := log qq52
     let qq54 := HeckeWeil.Money.scale 20480000 qq53
     let qq55 := qq54 + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq56 : ℝ := Nat.cast u.base.t
     let qq57 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq56
     let qq58 := log qq57
     let qq59 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 qq58
     let qq60 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq59
     let qq61 := qq51 + (qq55 + qq60)
     let qq62 := log qq56
     let qq63 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 qq62
     let qq64 : ℝ := Nat.cast (ParamV.steps u)
     let qq65 := qq64 * qq11
     let qq66 := log qq65
     let qq67 := HeckeWeil.Money.scale 20480000 qq66
     let qq68 := qq63 + qq67
     let qq69 := HeckeWeil.Money.scale 20480000 (log qq64)
     let qq70 := log (qq10 ^ 100)
     let qq71 := qq69 + HeckeWeil.Money.scale 97280000000 qq70
     let qq72 := qq68 + qq71
     let qq73 := log (qq56 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
     let qq74 := HeckeWeil.Money.scale 331026686540688937257170818109624116104396798976000000000000 qq73
     let qq75 := HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq74
     let qq76 := log (Nat.cast u.Y)
     let qq77 := HeckeWeil.Money.scale 331026686540688937257170818109624116104396798976000000000000 qq76
     let qq78 := qq77 + (HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let qq79 := qq75 + qq78
     let qq80 := qq61 + (qq72 + qq79)
     let qq81 := HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1) + (HeckeWeil.Money.scale 0 qq5 + qq7)
     have qq82 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (@HeckeWeil.Money.payRight 204800000000 qq14 _ qq12 qq13 (@HeckeWeil.Money.payLeft 204800000000 _ _ _ qq13 (@HeckeWeil.Money.payLeaf 302080000000 204800000000 qq13)))
     have qq83 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq82)
     let qq84 := qq12 + (HeckeWeil.Money.scale 506880000000 qq13 + HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq85 := HeckeWeil.Money.payScale 20480000 10000 (qq15 + qq81 + qq38 + qq80) (qq84 + qq81 + qq38 + qq80) qq13 qq83
     have qq86 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 10000)
     have qq87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq39) qq85 qq86
     have qq88 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq80 qq5 (@HeckeWeil.Money.payLeft 20480000 _ _ qq38 qq5 (@HeckeWeil.Money.payRight 20480000 qq81 _ qq84 qq5 qq9)))
     let qq89 := HeckeWeil.Money.scale 20480000 qq5
     have qq90 := HeckeWeil.Money.payRight _ _ _ qq89 _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq6)
     have qq91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000
       (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1)) _ qq90
     have qq92 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq84 _ qq91)
     have qq93 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq88 (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq92) (HeckeWeil.Money.flipEq _ _ (log_inv qq4))
     have qq94 := HeckeWeil.Money.payLeaf 204800000000 302080000000 qq13
     have qq95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq94
     let qq96 := qq89 + HeckeWeil.Money.scale 40960000 qq6
     let qq97 := HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1) + qq96
     have qq98 := HeckeWeil.Money.payLeft _ _ _ qq97 _ (HeckeWeil.Money.payRight _ _ _ qq12 _ qq95)
     have qq99 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq98)
     let qq100 := HeckeWeil.Money.scale 204800000000 qq13 + HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq101 := qq12 + qq100 + qq97
     have qq102 := HeckeWeil.Money.payScale 5120000 59000 (qq101 + qq38 + qq80) (qq84 + qq97 + qq38 + qq80) qq13 qq99
     have qq103 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (@HeckeWeil.Money.payLeft 5120000 qq20 _ qq26 qq17 (@HeckeWeil.Money.payLeft 5120000 _ _ _ qq17 (@HeckeWeil.Money.payLeaf 5120000 5120000 qq17)))
     have qq104 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq103)
     have qq105 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 59000)
     have qq106 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq104 qq105
     have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 qq17) _ (HeckeWeil.Money.payLeaf 0 5120000 qq19)
     have qq108 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq26 _ qq107)
     have qq109 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq108)
     have qq110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq19) _ (HeckeWeil.Money.payLeaf 5120000 5120000 qq17)
     have qq111 := HeckeWeil.Money.payLeft _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq26 _ qq110)
     have qq112 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq111)
     have qq113 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq109 (HeckeWeil.Money.payNeg _ _ _ _ qq112) (HeckeWeil.Money.weakenEq _ _ (log_inv qq16))
     have qq114 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq87 qq93) (HeckeWeil.Money.stepLL _ _ _ qq106 qq113)
     let qq115 := HeckeWeil.Money.scale 5120000 qq17 + HeckeWeil.Money.scale 0 qq19
     let qq116 := qq115 + qq26
     have qq117 := HeckeWeil.Money.payRight _ _ _ qq116 _ (@HeckeWeil.Money.payRight 20480000 _ qq36 qq30 qq34 (@HeckeWeil.Money.payRight 20480000 _ qq35 _ qq34 (@HeckeWeil.Money.payLeaf 0 20480000 qq34)))
     have qq118 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq117)
     let qq119 := HeckeWeil.Money.scale 0 qq34
     have qq120 := HeckeWeil.Money.payLeft _ _ _ qq119 _ (HeckeWeil.Money.payLeaf 0 20480000 qq32)
     have qq121 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq120)
     have qq122 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq121)
     have qq123 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq118 (HeckeWeil.Money.payNeg _ _ _ _ qq122) (@HeckeWeil.Money.weakenEq qq34 _ (@log_inv qq31))
     have qq124 := HeckeWeil.Money.payLeft _ _ _ qq97 _ (@HeckeWeil.Money.payLeft 9728000000000 _ qq12 qq100 qq11 (@HeckeWeil.Money.payRight 9728000000000 _ _ _ qq11 (@HeckeWeil.Money.payLeaf 0 9728000000000 qq11)))
     let qq125 := HeckeWeil.Money.scale 0 qq32
     let qq126 := qq125 + qq119
     let qq127 := qq30 + qq126
     let qq128 := qq116 + qq127
     have qq129 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq124)
     let qq130 := HeckeWeil.Money.scale 0 qq11
     let qq131 := HeckeWeil.Money.scale 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 1 + qq130
     let qq132 := qq131 + qq100 + qq97 + qq128
     have qq133 := HeckeWeil.Money.payScale 97280000000 100 (qq132 + qq80) (qq101 + qq128 + qq80) qq11 qq129
     have qq134 := HeckeWeil.Money.payLeft _ _ _ qq79 _ (@HeckeWeil.Money.payRight 97280000000 qq71 _ qq68 qq70 (@HeckeWeil.Money.payRight 97280000000 _ _ qq69 qq70 (@HeckeWeil.Money.payLeaf 97280000000 97280000000 qq70)))
     have qq135 := HeckeWeil.Money.payRight _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq61 _ qq134)
     have qq136 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq10 100)
     have qq137 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq133 qq135 qq136
     have qq138 := HeckeWeil.Money.payLeft _ _ _ qq97 _
       (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989759999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq131 qq100 _
       (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989759999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq130 _
       (@HeckeWeil.Money.payLeaf 22943459644135150241294509403178047487195742137026558580531199999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 3310266865406889372571708181096241161043967989759999795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let qq139 := HeckeWeil.Money.scale 194560000000 qq70
     let qq140 := qq69 + qq139
     let qq141 := qq68 + qq140
     let qq142 := qq61 + (qq141 + qq79)
     have qq143 := HeckeWeil.Money.payLeft _ _ _ qq142 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq138)
     let qq144 := HeckeWeil.Money.scale 22943459644135150241294509403178047487195742137026558580531199999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 1 + qq130
     let qq145 := qq144 + qq100
     let qq146 := qq145 + qq97 + qq128
     let qq147 := qq146 + qq142
     have qq148 := HeckeWeil.Money.payScale 331026686540688937257170818109624116104396798975999979520000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq147 (qq132 + qq142) 1 qq143
     have qq149 := HeckeWeil.Money.payLeft _ _ _ qq97 _ (@HeckeWeil.Money.payRight 331026686540688937257170818109624116104396798975999979520000 qq100 _ qq144 _
       (@HeckeWeil.Money.payRight 331026686540688937257170818109624116104396798975999979520000 _ _ _ _
       (@HeckeWeil.Money.payLeaf 331026686540688937257170818109624116104396798975999979520000 331026686540688937257170818109624116104396798975999979520000 _)))
     have qq150 := HeckeWeil.Money.payLeft _ _ _ qq142 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq149)
     have qq151 := HeckeWeil.Money.payScale 331026686540688937257170818109624116104396798975999979520000 1 qq147
       (qq144 + (HeckeWeil.Money.scale 204800000000 qq13 + HeckeWeil.Money.scale 662053373081377874514341636219248232208793597951999959040000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq97 + qq128 + qq142)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq150
     have qq152 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq148 qq151 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq153 := HeckeWeil.Money.payRight _ _ _ qq141 _ (@HeckeWeil.Money.payLeft 331026686540688937257170818109624116104396798975999979520000 qq75 _ qq78 _
       (@HeckeWeil.Money.payLeft 331026686540688937257170818109624116104396798975999979520000 _ _ qq74 _
       (@HeckeWeil.Money.payLeaf 331026686540688937257170818109624116104396798975999979520000 331026686540688937257170818109624116104396798975999979520000 _)))
     have qq154 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq61 _ qq153)
     have qq155 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq150 qq154 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have qq156 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq123 qq137) (HeckeWeil.Money.stepLL _ _ _ qq152 qq155)
     have qq157 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043967989760000 3310266865406889372571708181096241161043967959040000 (log 1)
     have qq158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq157
     have qq159 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq158)
     let qq160 := HeckeWeil.Money.scale 662053373081377874514341636219248232208793597951999959040000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq74
     let qq161 := qq141 + (qq160 + qq78)
     have qq162 := HeckeWeil.Money.payLeft _ _ _ (qq61 + qq161) _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq159)
     have qq163 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3310266865406889372571708181096241161043967959040000 _) qq162 (HeckeWeil.Money.flipEq _ _ log_one)
     have qq164 := HeckeWeil.Money.payRight _ _ _ qq51 _ (@HeckeWeil.Money.payLeft 20480000 _ qq55 qq60 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq54 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     let qq165 := qq145 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935948800000 (log 1) + qq96) + qq128
     have qq166 := HeckeWeil.Money.payRight _ _ _ qq165 _ (HeckeWeil.Money.payLeft _ _ _ qq161 _ qq164)
     have qq167 := HeckeWeil.Money.payLeaf 20480000 20480000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq167
     have qq169 := HeckeWeil.Money.payRight _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq77 _ qq168)
     let qq170 := qq51 + (qq54 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq60)
     have qq171 := HeckeWeil.Money.payRight _ _ _ qq170 _ (HeckeWeil.Money.payRight _ _ _ qq141 _ qq169)
     let qq172 := qq77 + (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let qq173 := qq170 + (qq141 + (qq160 + qq172))
     let qq174 := qq165 + qq173
     have qq175 := HeckeWeil.Money.payScale 20480000 1 (qq165 + (qq170 + qq161)) qq174 (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq165 _ qq171)
     have qq176 := HeckeWeil.Money.payLeaf 20480000 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq176
     have qq178 := HeckeWeil.Money.payRight _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq77 _ qq177)
     have qq179 := HeckeWeil.Money.payRight _ _ _ qq170 _ (HeckeWeil.Money.payRight _ _ _ qq141 _ qq178)
     have qq180 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq175 (HeckeWeil.Money.payRight _ _ _ qq165 _ qq179)
     have qq181 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq166 qq180 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have qq182 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 40960000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq183 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6620533730813778745143416362192482322087935948800000 (log 1)) _ qq182
     have qq184 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq183)
     have qq185 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq184)
     have qq186 := HeckeWeil.Money.payScale 20480000 2 qq174
       (qq145 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935948800000 (log 1) + qq96) + qq128 + qq173) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq185
     have qq187 := HeckeWeil.Money.payLeaf 6620533730813778745143416362192482322087935948800000 20480000 (log 1)
     have qq188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq187
     have qq189 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq188)
     have qq190 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payLeft _ _ _ qq128 _ qq189)
     have qq191 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq165 _ qq179) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq186 qq190) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have qq192 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (@HeckeWeil.Money.payRight 20480000 _ qq26 qq115 qq25 (@HeckeWeil.Money.payRight 20480000 _ _ qq23 qq25 (@HeckeWeil.Money.payLeaf 0 20480000 qq25)))
     let qq193 := qq145 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935969280000 (log 1) + qq96)
     have qq194 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq192)
     let qq195 := HeckeWeil.Money.scale 0 qq25
     let qq196 := qq23 + qq195
     let qq197 := qq115 + qq196
     have qq198 := HeckeWeil.Money.payScale 10240000 2 (qq193 + (qq197 + qq127) + qq173) (qq193 + qq128 + qq173) qq25 qq194
     have qq199 := HeckeWeil.Money.payLeft _ _ _ qq127 _ (@HeckeWeil.Money.payRight 10240000 qq196 _ qq115 qq22 (@HeckeWeil.Money.payLeft 10240000 qq23 _ qq195 qq22 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq22)))
     have qq200 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq199)
     have qq201 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq198 qq200 (@HeckeWeil.Money.weakenEq _ qq22 (@HeckeWeil.Money.DB.sqrtLog qq21 (@sqrt_nonneg qq18)))
     have qq202 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq163 qq181) (HeckeWeil.Money.stepLL _ _ _ qq191 qq201)
     have qq203 := HeckeWeil.Money.payRight _ _ _ qq141 _ (@HeckeWeil.Money.payLeft 331026686540688937257170818109624116104396798976000000000000 _ qq160 qq172 qq73
       (@HeckeWeil.Money.payRight 331026686540688937257170818109624116104396798976000000000000 _ qq74 _ qq73 (@HeckeWeil.Money.payLeaf 0 331026686540688937257170818109624116104396798976000000000000 qq73)))
     let qq204 := qq115 + (HeckeWeil.Money.scale 20480000 qq22 + qq195)
     let qq205 := qq193 + (qq204 + qq127)
     have qq206 := HeckeWeil.Money.payRight _ _ _ qq205 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq203)
     let qq207 := HeckeWeil.Money.scale 0 qq73
     let qq208 := HeckeWeil.Money.scale 662053373081377874514341636219248232208793597951999959040000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq207 + qq172
     let qq209 := qq205 + (qq170 + (qq141 + qq208))
     have qq210 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989760000 100000000 qq209 (qq205 + qq173) qq73 qq206
     have qq211 := HeckeWeil.Money.payLeft _ _ _ qq208 _ (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 qq68 _ qq140 qq62
       (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 qq63 _ qq67 qq62
       (@HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043967989760000 3310266865406889372571708181096241161043967989760000 qq62)))
     have qq212 := HeckeWeil.Money.payRight _ _ _ qq205 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq211)
     let qq213 := HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 qq62
     let qq214 := qq213 + qq67 + qq140 + qq208
     let qq215 := qq170 + qq214
     let qq216 := qq205 + qq215
     have qq217 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989760000 1 qq209 qq216 qq62 qq212
     have qq218 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq56)
     have qq219 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq218)
     have qq220 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq210 qq217 qq219
     have qq221 := HeckeWeil.Money.payRight _ _ _ qq204 _ (@HeckeWeil.Money.payLeft 20480000 _ qq30 qq126 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq29 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     have qq222 := HeckeWeil.Money.payLeft _ _ _ qq215 _ (HeckeWeil.Money.payRight _ _ _ qq193 _ qq221)
     let qq223 := HeckeWeil.Money.scale 0 (log √(1)) + qq29 + qq126
     let qq224 := qq204 + qq223
     have qq225 := HeckeWeil.Money.payScale 10240000 2 (qq193 + qq224 + qq215) qq216 (log √(1)) qq222
     have qq226 := HeckeWeil.Money.payLeaf 6620533730813778745143416362192482322087935969280000 10240000 (log 1)
     have qq227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq226
     have qq228 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq227)
     have qq229 := HeckeWeil.Money.payLeft _ _ _ qq215 _ (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq228)
     have qq230 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
     have qq231 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq230)
     have qq232 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq225 qq229 qq231
     have qq233 := HeckeWeil.Money.payLeft _ _ _ qq223 _ (@HeckeWeil.Money.payRight 10240000 qq196 _ qq115 qq22 (@HeckeWeil.Money.payLeft 10240000 qq23 _ qq195 qq22 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq22)))
     let qq234 := HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1) + qq96
     let qq235 := qq145 + qq234
     have qq236 := HeckeWeil.Money.payLeft _ _ _ qq215 _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq233)
     have qq237 := HeckeWeil.Money.payScale 5120000 2 (qq235 + (qq197 + qq223) + qq215) (qq235 + qq224 + qq215) qq22 qq236
     have qq238 := HeckeWeil.Money.payRight _ _ _ qq235 _ (@HeckeWeil.Money.payLeft 5120000 qq197 _ qq223 qq19 (@HeckeWeil.Money.payLeft 5120000 qq115 qq20 qq196 qq19 (@HeckeWeil.Money.payRight 5120000 _ _ _ qq19
       (HeckeWeil.Money.payLeaf 0 5120000 qq19))))
     have qq239 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq16) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 29500)
     have qq240 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq239)
     have qq241 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq237 (HeckeWeil.Money.payLeft _ _ _ qq215 _ qq238) qq240
     have qq242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 qq53)
     have qq243 := HeckeWeil.Money.payRight _ _ _ qq51 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq242)
     let qq244 := qq235 + (qq20 + qq196 + qq223)
     have qq245 := HeckeWeil.Money.payRight _ _ _ qq244 _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq243)
     have qq246 := HeckeWeil.Money.payLeaf 0 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq247 := HeckeWeil.Money.scale 0 qq53
     have qq248 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payRight _ _ _ qq247 _ qq246)
     have qq249 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq248)
     have qq250 := HeckeWeil.Money.payRight 20480000 qq49 (HeckeWeil.Money.scale 40960000 qq48) (HeckeWeil.Money.scale 20480000 (log (ParamV.g u))) qq48 (HeckeWeil.Money.payLeaf 20480000 20480000 qq48)
     let qq251 := qq247 + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq252 := qq251 + qq60
     have qq253 := HeckeWeil.Money.payLeft _ _ _ qq252 _ (HeckeWeil.Money.payRight _ _ _ qq46 _ qq250)
     have qq254 := HeckeWeil.Money.payRight _ _ _ qq244 _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq253)
     have qq255 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq244 _ qq249) qq254
     have qq256 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq4) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 5000)
     have qq257 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.rr (√(1)))
     have qq258 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq257 (HeckeWeil.Money.NormLemma.rr (ParamV.g u))
     have qq259 := HeckeWeil.Money.NormLemma.tr _ _ _ qq258 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm _ _)))
     have qq260 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 59000 :)
     have qq261 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 59000
     have qq262 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 58999)
     have qq263 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 58999
     have qq264 := HeckeWeil.Money.NormLemma.tr _ _ _ qq261 (HeckeWeil.Money.NormLemma.tr _ _ _ qq262 qq263)
     have qq265 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq264)
     have qq266 := HeckeWeil.Money.NormLemma.tr _ _ _ qq265 (HeckeWeil.Money.NormLemma.ti1' qq18)
     have qq267 := HeckeWeil.Money.NormLemma.co sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq260 qq266)
     have qq268 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq259 (HeckeWeil.Money.NormLemma.co sqrt _ _ qq267)
     have qq269 := HeckeWeil.Money.NormLemma.tr _ _ _ qq268 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq24) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm _ qq24)))
     have qq270 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq33) qq269
     have qq271 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
     have qq272 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq271 (@HeckeWeil.Money.NormLemma.tr _ _ qq47 (@HeckeWeil.Money.NormLemma.tiass qq24 _ qq33) (@HeckeWeil.Money.NormLemma.co₂ _ qq24 qq24 _ qq43
       (@HeckeWeil.Money.NormLemma.rr qq24) (@HeckeWeil.Money.NormLemma.tiass _ _ qq33)))
     have qq273 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ qq33) qq272
     have qq274 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq33 _) qq273
     have qq275 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 10000 :)
     have qq276 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 10000
     have qq277 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 9999)
     have qq278 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 9999
     have qq279 := HeckeWeil.Money.NormLemma.tr _ _ _ qq276 (HeckeWeil.Money.NormLemma.tr _ _ _ qq277 qq278)
     have qq280 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq279)
     have qq281 := HeckeWeil.Money.NormLemma.tr _ _ _ qq280 (HeckeWeil.Money.NormLemma.ti1' (qq4⁻¹))
     have qq282 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq270 qq274) (HeckeWeil.Money.NormLemma.tr _ _ _ qq275 qq281)
     have qq286 := HeckeWeil.Money.payRight _ _ _ qq20 _ (@HeckeWeil.Money.payRight 20480000 qq195 _ qq23 qq25 (@HeckeWeil.Money.payLeaf 0 20480000 qq25))
     have qq287 := HeckeWeil.Money.payRight _ _ _ qq235 _ (HeckeWeil.Money.payLeft _ _ _ qq223 _ qq286)
     have qq288 := HeckeWeil.Money.payLeft _ _ _ (qq51 + qq252 + qq214) _ qq287
     have qq289 := HeckeWeil.Money.payRight 20480000 qq45 (HeckeWeil.Money.scale 40960000 qq44) qq42 qq44 (HeckeWeil.Money.payLeaf 20480000 20480000 qq44)
     have qq290 := HeckeWeil.Money.payLeft _ _ _ qq252 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq289)
     let qq291 := qq235 + (qq27 + qq223)
     have qq292 := HeckeWeil.Money.payRight _ _ _ qq291 _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq290)
     have qq297 := fun (qq293 : 0 < qq52) => have qq296 := (fun (qq294 : qq47 ≤ 0) => have qq295 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq47) qq294 :); (HeckeWeil.Money.absurdLe _ _ qq295 qq293 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq296 :)
     have qq304 := HeckeWeil.Money.payLeaf 20480000 20480000 (log (ParamV.g u))
     have qq305 := HeckeWeil.Money.payRight _ _ _ qq46 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq304)
     have qq306 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq305)
     let qq307 := HeckeWeil.Money.scale 40960000 (log (ParamV.g u)) + qq49
     have qq308 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (@HeckeWeil.Money.payLeft 20480000 qq42 _ qq45 qq41 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq41))
     have qq309 := HeckeWeil.Money.payLeft _ _ _ qq214 _ (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq308)
     have qq310 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq291 _ qq306) (HeckeWeil.Money.payRight _ _ _ qq291 _ qq309)
     have qq316 := fun (qq311 : 0 < qq47) (qq312 : 0 ≤ qq24) => have qq315 := (fun (qq313 : qq43 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq312 qq313) qq311 :); (HeckeWeil.Money.refuteLe _ _ qq315 :)
     have qq320 := HeckeWeil.Money.payLeft _ _ _ qq208 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq140 qq66 (@HeckeWeil.Money.payRight 20480000 _ qq67 qq213 qq66 (@HeckeWeil.Money.payLeaf 0 20480000 qq66)))
     let qq321 := HeckeWeil.Money.scale 40960000 qq41 + qq45 + qq307 + qq252
     have qq322 := HeckeWeil.Money.payRight _ _ _ qq291 _ (HeckeWeil.Money.payRight _ _ _ qq321 _ qq320)
     have qq323 := HeckeWeil.Money.payLeaf 20480000 20480000 (log qq64)
     let qq324 := HeckeWeil.Money.scale 0 qq66
     let qq325 := qq213 + qq324
     have qq326 := HeckeWeil.Money.payRight _ _ _ qq325 _ (HeckeWeil.Money.payLeft _ _ _ qq139 _ qq323)
     have qq327 := HeckeWeil.Money.payRight _ _ _ qq321 _ (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq326)
     have qq328 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968010240000 20480000 qq28
     have qq329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log √(1))) _ qq328
     have qq330 := HeckeWeil.Money.payRight _ _ _ qq27 _ (HeckeWeil.Money.payLeft _ _ _ qq126 _ qq329)
     let qq331 := HeckeWeil.Money.scale 40960000 (log qq64) + qq139
     let qq332 := qq325 + qq331 + qq208
     have qq333 := HeckeWeil.Money.payLeft _ _ _ (qq321 + qq332) _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq330)
     have qq334 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq291 _ qq327) qq333
     have qq340 := fun (qq335 : 0 < qq43) (qq336 : 0 ≤ qq40) => have qq339 := (fun (qq337 : ParamV.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq337 qq336) qq335 :); (HeckeWeil.Money.refuteLe _ _ qq339 :)
     have qq341 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq31) (sqrt_nonneg qq11)
     have qq342 := HeckeWeil.Money.DB.mulNN _ _ (sqrt_nonneg 1) qq341
     let qq346 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043968030720000 qq28
     have qq347 := HeckeWeil.Money.payLeft _ _ _ qq346 _ (HeckeWeil.Money.payLeaf 0 20480000 (log √(1)))
     have qq348 := HeckeWeil.Money.payRight _ _ _ qq27 _ (HeckeWeil.Money.payLeft _ _ _ qq126 _ qq347)
     let qq349 := qq46 + qq307
     let qq350 := qq349 + qq252
     let qq351 := qq350 + qq332
     have qq352 := HeckeWeil.Money.payLeft _ _ _ qq351 _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq348)
     have qq353 := HeckeWeil.Money.payRight _ _ _ qq125 _ (HeckeWeil.Money.payLeaf 0 20480000 qq34)
     have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (log √(1)) + qq346) _ qq353
     have qq355 := HeckeWeil.Money.payRight _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq354)
     have qq356 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq352 (HeckeWeil.Money.payLeft _ _ _ qq351 _ qq355)
     have qq362 := fun (qq357 : 0 < qq43) (qq358 : 0 ≤ ParamV.g u) => have qq361 := (fun (qq359 : qq40 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq358 qq359) qq357 :); (HeckeWeil.Money.refuteLe _ _ qq361 :)
     have qq366 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968020480000 10240000 qq28
     have qq367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (log √(1))) _ qq366
     let qq368 := qq125 + qq35
     have qq369 := HeckeWeil.Money.payRight _ _ _ qq27 _ (HeckeWeil.Money.payLeft _ _ _ qq368 _ qq367)
     have qq370 := HeckeWeil.Money.payLeft _ _ _ qq351 _ (HeckeWeil.Money.payRight _ _ _ qq235 _ qq369)
     let qq371 := HeckeWeil.Money.scale 20480000 (log √(1)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043968020480000 qq28
     have qq372 := HeckeWeil.Money.payRight _ _ _ qq371 _ (@HeckeWeil.Money.payLeft 20480000 qq125 _ qq35 qq32 (HeckeWeil.Money.payLeaf 0 20480000 qq32))
     have qq373 := HeckeWeil.Money.payRight _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq372)
     let qq374 := qq27 + (qq371 + qq36)
     let qq375 := qq235 + qq374
     have qq376 := HeckeWeil.Money.payScale 10240000 2 (qq235 + (qq27 + (qq371 + qq368)) + qq351) (qq375 + qq351) qq32 (HeckeWeil.Money.payLeft _ _ _ qq351 _ qq373)
     have qq382 := fun (qq377 : 0 ≤ qq65) (qq378 : 0 < qq64) => have qq381 := (fun (qq379 : qq11 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPM _ _ qq378 qq379) qq377 :); (HeckeWeil.Money.refuteLt _ _ qq381 :)
     have qq384 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq64)
     have qq385 := HeckeWeil.Money.Translate.yes _ _ qq384 (And.left (ParamV.steps_bounds u))
     have qq386 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq385
     have qq390 := HeckeWeil.Money.payRight _ _ _ qq349 _ (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043967989760000 _ qq60 qq251 _
       (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 _ _ qq59 _ (@HeckeWeil.Money.payLeaf 0 3310266865406889372571708181096241161043967989760000 _)))
     let qq391 := qq63 + qq324
     let qq392 := qq391 + qq331
     let qq393 := qq392 + qq208
     have qq394 := HeckeWeil.Money.payRight _ _ _ qq375 _ (HeckeWeil.Money.payLeft _ _ _ qq393 _ qq390)
     have qq395 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043967989760000 3310266865406889372571708181096241161043967989760000 qq62
     have qq396 := HeckeWeil.Money.payLeft _ _ _ qq331 _ (HeckeWeil.Money.payLeft _ _ _ qq324 _ qq395)
     have qq397 := HeckeWeil.Money.payRight _ _ _ qq350 _ (HeckeWeil.Money.payLeft _ _ _ qq208 _ qq396)
     have qq398 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq394 (HeckeWeil.Money.payRight _ _ _ qq375 _ qq397)
     have qq399 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043967989760000 3310266865406889372571708181096241161043967989760000 qq58
     have qq400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq399
     have qq401 := HeckeWeil.Money.payRight _ _ _ qq349 _ (HeckeWeil.Money.payRight _ _ _ qq251 _ qq400)
     have qq402 := HeckeWeil.Money.payRight _ _ _ qq375 _ (HeckeWeil.Money.payLeft _ _ _ qq393 _ qq401)
     let qq404 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq56)
     have qq408 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq57) _ (HeckeWeil.Money.payLeaf 0 1 qq404)
     let qq409 := HeckeWeil.Money.scale 1 qq11
     have qq410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq404) _ (HeckeWeil.Money.payLeaf 1 1 qq57)
     have qq416 := fun (qq403 : qq404 = qq57) (qq405 : 0 < qq11) (qq406 : qq11 ≤ qq404) => have qq411 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq409 _ qq408) (HeckeWeil.Money.payRight _ _ _ qq409 _ qq410)
       (HeckeWeil.Money.weakenEq _ _ qq403) :); have qq412 := (HeckeWeil.Money.stepLT _ _ _ qq411 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq11 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 qq409 _ _ qq11
       (@HeckeWeil.Money.payLeaf 1 1 qq11)) qq405) :); have qq415 := (fun (qq407 : qq57 ≤ 0) => have qq413 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq57 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq57 qq410)
       (@HeckeWeil.Money.payZero 1 _) qq407) (@HeckeWeil.Money.payLe 1 _ _ _ qq11 qq404 (@HeckeWeil.Money.payLeft 1 qq409 _ _ qq11 (@HeckeWeil.Money.payLeaf 1 1 qq11)) (HeckeWeil.Money.payRight _ _ _ qq409 _ qq408) qq406) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq412 qq413) :) :); (HeckeWeil.Money.refuteLe _ _ qq415 :)
     have qq417 := HeckeWeil.Money.NormLemma.ticomm qq56 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq418 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq424 := fun (qq419 : 0 < qq65) (qq420 : 0 ≤ qq64) => have qq423 := (fun (qq421 : qq11 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq420 qq421) qq419 :); (HeckeWeil.Money.refuteLe _ _ qq423 :)
     have qq425 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq64)
     have qq426 := HeckeWeil.Money.DB.rpPos _ qq56 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq427 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq56 qq56
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq56)))
     have qq428 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq10) qq427
     have qq429 := HeckeWeil.Money.Translate.yes _ _ qq428 (Param.r_eq u.base)
     have qq430 := HeckeWeil.Money.stepTL _ _ _ qq426 (HeckeWeil.Money.flipEq _ _ qq429)
     have qq431 := HeckeWeil.Money.DB.logPosLe _ _ qq430 (HeckeWeil.Money.weakenEq _ _ qq429)
     have qq435 := HeckeWeil.Money.payLeft _ _ _ qq234 _
       (@HeckeWeil.Money.payLeft 22943459644135150241294509403178047487195742137026558580531199999999999999999999999999999999999999999999997955370650353251951096798500026385120131064236836511846172 _ qq144 qq100 _
       (@HeckeWeil.Money.payLeft 22943459644135150241294509403178047487195742137026558580531199999999999999999999999999999999999999999999997955370650353251951096798500026385120131064236836511846172 _ _ qq130 _
       (@HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968000000000 22943459644135150241294509403178047487195742137026558580531199999999999999999999999999999999999999999999997955370650353251951096798500026385120131064236836511846172 _)))
     let qq436 := qq251 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 qq58)
     let qq437 := qq349 + qq436
     let qq438 := qq437 + qq393
     have qq439 := HeckeWeil.Money.payLeft _ _ _ qq438 _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq435)
     let qq440 := HeckeWeil.Money.scale 3310266865406889372571708181096241161043968000000000 1 + qq130 + qq100
     let qq441 := qq440 + qq234 + qq374 + qq438
     have qq442 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989759999795199999999999999999999999999999999999999999999999999705002258022399646673899653733427372692405747631873012 6931 qq441 (qq375 + qq438) 1 qq439
     have qq443 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158886670000 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050022580223996466738996537334273726924057476318730120000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq444 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1)) _ qq443
     have qq445 := HeckeWeil.Money.payRight _ _ _ qq440 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq444)
     have qq446 := HeckeWeil.Money.payLeft _ _ _ qq438 _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq445)
     let qq447 := qq440 + (HeckeWeil.Money.scale 66205337308137787451434163621924823220879359795199995903999999999999999999999999999999999999999999999999994100475495140495829096427396732089965199050668477616790000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1) + qq96) + qq374 + qq438
     have qq448 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989759999795199999999999999999999999999999999999999999999999999705002258022399646673899653733427372692405747631873012 10000 qq441 qq447 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) qq446
     have qq449 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq442 qq448 HeckeWeil.Money.LogConst.lower
     have qq450 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050022580223996466738996537334273726924057476318771080000 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1)) _ qq450
     have qq452 := HeckeWeil.Money.payRight _ _ _ qq440 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq451)
     have qq453 := HeckeWeil.Money.payLeft _ _ _ qq438 _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq452)
     let qq454 := HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050022580223996466738996537334273726924057476318771080000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1) + qq96
     let qq455 := qq440 + qq454 + qq374 + qq438
     have qq456 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989759999795199999999999999999999999999999999999999999999999999705045291491649936235743085939781623827499319215884571 10000 qq455 qq447 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) qq453
     have qq457 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968000000000 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 1
     have qq458 := HeckeWeil.Money.payLeft _ _ _ qq100 _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq457)
     have qq459 := HeckeWeil.Money.payLeft _ _ _ qq374 _ (HeckeWeil.Money.payLeft _ _ _ qq454 _ qq458)
     let qq460 := HeckeWeil.Money.scale 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955377270886982764875543643442747312613386324772511846172 1 + qq130
     let qq461 := qq460 + qq100 + qq454 + qq374
     have qq462 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989759999795199999999999999999999999999999999999999999999999999705045291491649936235743085939781623827499319215884571 6932 qq455 (qq461 + qq438) 1
       (HeckeWeil.Money.payLeft _ _ _ qq438 _ qq459)
     have qq463 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq456 qq462 HeckeWeil.Money.LogConst.upper
     have qq464 := HeckeWeil.Money.payLeaf 331026686540688937257170818109624116104396798975999979520000 331026686540688937257170818109624116104396798975999979520000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq465 := HeckeWeil.Money.payLeft _ _ _ qq172 _ (HeckeWeil.Money.payLeft _ _ _ qq207 _ qq464)
     have qq466 := HeckeWeil.Money.payRight _ _ _ qq437 _ (HeckeWeil.Money.payRight _ _ _ qq392 _ qq465)
     have qq467 := HeckeWeil.Money.payLeaf 331026686540688937257170818109624116104396798976000000000000 331026686540688937257170818109624116104396798975999979520000 qq76
     have qq468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq467
     let qq469 := HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq207
     have qq470 := HeckeWeil.Money.payRight _ _ _ qq392 _ (HeckeWeil.Money.payRight _ _ _ qq469 _ qq468)
     have qq471 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq470)
     have qq472 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq473 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq474 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq473
     have qq475 := HeckeWeil.Money.NormLemma.tr _ _ _ qq474 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq476 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq475
     have qq477 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq476) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
     have qq478 := HeckeWeil.Money.Translate.yes _ _ qq477 (ParamV.y_big u)
     have qq479 := HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) qq478
     have qq480 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq461 _ qq466) qq471 qq479
     have qq482 := HeckeWeil.Money.payRight _ _ _ qq391 _ (HeckeWeil.Money.payLeft _ _ _ qq139 _ qq323)
     have qq483 := HeckeWeil.Money.payLeft _ _ _ (qq469 + (HeckeWeil.Money.scale 662053373081377874514341636219248232208793597951999979520000 qq76 + (HeckeWeil.Money.scale 40960000 (log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq482
     have qq484 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq483)
     have qq485 := HeckeWeil.Money.payLeaf 662053373081377874514341636219248232208793597951999979520000 20480000 qq76
     have qq486 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq485
     let qq487 := qq391 + qq140
     have qq488 := HeckeWeil.Money.payRight _ _ _ qq487 _ (HeckeWeil.Money.payRight _ _ _ qq469 _ qq486)
     have qq489 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq488)
     have qq490 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq64) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
     have qq491 := HeckeWeil.Money.Translate.yes _ _ qq490 (And.right (ParamV.steps_bounds u))
     have qq492 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq484 qq489 (HeckeWeil.Money.DB.logPosLe _ _ qq386 qq491)
     have qq493 := HeckeWeil.Money.payLeaf 331026686540688937257170818109624116104396798976000000000000 331026686540688937257170818109624116104396798976000000000000 qq76
     have qq494 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq493
     have qq495 := HeckeWeil.Money.payRight _ _ _ qq487 _ (HeckeWeil.Money.payRight _ _ _ qq469 _ qq494)
     have qq496 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq495)
     have qq497 := HeckeWeil.Money.payLeaf 0 331026686540688937257170818109624116104396798976000000000000 qq73
     have qq498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq497
     have qq499 := HeckeWeil.Money.payRight _ _ _ qq487 _ (HeckeWeil.Money.payLeft _ _ _ qq172 _ qq498)
     have qq500 := HeckeWeil.Money.payRight _ _ _ qq461 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq499)
     have qq501 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 8) (Nat.cast 1 * (10 ^ 8)⁻¹) :))
     have qq502 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have qq503 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have qq504 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have qq505 := HeckeWeil.Money.NormLemma.tr _ _ _ qq502 (HeckeWeil.Money.NormLemma.tr _ _ _ qq503 qq504)
     have qq506 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq505
     have qq507 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq506) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have qq508 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq507
     have qq509 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have qq510 := HeckeWeil.Money.NormLemma.tr _ _ _ qq501 (HeckeWeil.Money.NormLemma.tr _ _ _ qq508 qq509)
     have qq511 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq510
     have qq512 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq56) qq511
     have qq513 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)) qq512
     have qq514 := HeckeWeil.Money.Translate.yes _ _ qq513 (ParamV.y_small u)
     have qq515 := HeckeWeil.Money.DB.logPosLe _ _ (@HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq478) qq514
     have qq516 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq496 qq500 qq515
     have qq517 := HeckeWeil.Money.payLeaf 97280000000 97280000000 qq70
     have qq518 := HeckeWeil.Money.payRight _ _ _ qq391 _ (HeckeWeil.Money.payRight _ _ _ qq69 _ qq517)
     let qq519 := qq75 + qq172
     have qq520 := HeckeWeil.Money.payRight _ _ _ qq437 _ (HeckeWeil.Money.payLeft _ _ _ qq519 _ qq518)
     have qq521 := HeckeWeil.Money.payLeaf 204800000000 97280000000 qq13
     have qq522 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 331026686540688937257170818109624116104396798975999979520000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq521
     have qq523 := HeckeWeil.Money.payLeft _ _ _ qq454 _ (HeckeWeil.Money.payRight _ _ _ qq460 _ qq522)
     let qq524 := qq391 + qq71 + qq519
     have qq525 := HeckeWeil.Money.payLeft _ _ _ (qq437 + qq524) _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq523)
     have qq526 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq10 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq10 qq10 _ _ (HeckeWeil.Money.NormLemma.rr qq10) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq10 99))
     have qq527 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq526 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have qq528 := HeckeWeil.Money.Translate.yes _ _ qq527 (@And.left _ _ (@ParamV.P_bounds u))
     have qq529 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq430) qq528
     have qq530 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq461 _ qq520) qq525 qq529
     have qq531 := HeckeWeil.Money.payRight _ _ _ qq63 _ (HeckeWeil.Money.payLeaf 0 20480000 qq66)
     have qq532 := HeckeWeil.Money.payLeft _ _ _ qq519 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq531)
     let qq533 := qq51 + qq436
     let qq534 := qq460 + qq14
     let qq535 := qq534 + qq454 + qq374
     have qq536 := HeckeWeil.Money.payRight _ _ _ qq535 _ (HeckeWeil.Money.payRight _ _ _ qq533 _ qq532)
     let qq540 := qq72 + qq519
     have qq541 := HeckeWeil.Money.payLeft _ _ _ (qq533 + qq540) _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq374 qq6 (@HeckeWeil.Money.payRight 20480000 _ qq454 qq534 qq6 (@HeckeWeil.Money.payRight 20480000 _ qq96 _ qq6 qq90)))
     have qq542 := HeckeWeil.Money.payLeft _ _ _ qq540 _ (@HeckeWeil.Money.payRight 20480000 qq436 _ qq51 qq53 (@HeckeWeil.Money.payLeft 20480000 qq251 qq55 _ qq53 (@HeckeWeil.Money.payLeft 20480000 qq247 qq54 _ qq53
       (HeckeWeil.Money.payLeaf 0 20480000 qq53))))
     let qq543 := qq89 + qq7
     let qq544 := qq534 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050022580223996466738996537334273726924057476318771080000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1) + qq543)
     let qq545 := qq544 + qq374
     have qq546 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq430) qq528
     have qq547 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq4) (HeckeWeil.Money.DB.evenPos _ 10000 qq546)
     have qq549 := HeckeWeil.Money.payRight _ _ _ qq545 _ (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 _ _ qq540 qq58
       (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043967989760000 _ _ qq51 qq58 (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043967989760000 _ _ qq55 qq58 qq400)))
     have qq550 := HeckeWeil.Money.payRight _ _ _ qq27 _ (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 qq371 _ qq36 qq28
       (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043967989760000 _ _ _ qq28 (@HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968020480000 3310266865406889372571708181096241161043967989760000 qq28)))
     let qq551 := qq51 + (qq55 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq59)) + qq540
     have qq552 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payRight _ _ _ qq544 _ qq550)
     have qq556 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq404) _ (HeckeWeil.Money.payLeaf 0 1 qq57)
     have qq557 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq57) _ (HeckeWeil.Money.payLeaf 1 1 qq404)
     have qq562 := fun (qq553 : qq404 = qq57) (qq554 : qq404 ≤ qq11) => have qq558 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq409 _ qq556) (HeckeWeil.Money.payRight _ _ _ qq409 _ qq557)
       (HeckeWeil.Money.flipEq _ _ qq553) :); have qq561 := (fun (qq555 : qq11 < qq57) => have qq559 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq404 qq11 (HeckeWeil.Money.payRight _ _ _ qq409 _ qq557)
       (@HeckeWeil.Money.payLeft 1 qq409 _ _ qq11 (@HeckeWeil.Money.payLeaf 1 1 qq11)) qq554) (@HeckeWeil.Money.payLt 0 _ _ _ qq11 qq57 (@HeckeWeil.Money.payLeft 1 qq409 _ _ qq11 (@HeckeWeil.Money.payLeaf 1 1 qq11))
       (HeckeWeil.Money.payRight _ _ _ qq409 _ qq556) qq555) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq558 qq559) :) :); (HeckeWeil.Money.refuteLt _ _ qq561 :)
     have qq563 := HeckeWeil.Money.DB.logPosLe _ _ qq426 (HeckeWeil.Money.flipEq _ _ qq429)
     have qq564 := HeckeWeil.Money.protectCut _ qq562 (HeckeWeil.Money.DB.rpLog _ _ _ qq417 qq418) qq563
     have qq567 := HeckeWeil.Money.payRight _ _ _ qq27 _ (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043968000000000 qq30 _ qq36 qq28
       (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043968000000000 qq29 _ _ qq28 (@HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043968010240000 3310266865406889372571708181096241161043968000000000 qq28)))
     let qq568 := HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050446294382768548578685715981454045792671104222771080000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1) + qq543
     let qq569 := qq131 + qq14 + qq568
     have qq570 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payRight _ _ _ qq569 _ qq567)
     have qq571 := HeckeWeil.Money.payLeaf 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 3310266865406889372571708181096241161043968000000000 1
     have qq572 := HeckeWeil.Money.payLeft _ _ _ qq14 _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq571)
     let qq573 := qq27 + (HeckeWeil.Money.scale 20480000 (log √(1)) + HeckeWeil.Money.scale 6620533730813778745143416362192482322087936010240000 qq28 + qq36)
     have qq574 := HeckeWeil.Money.payLeft _ _ _ qq573 _ (HeckeWeil.Money.payLeft _ _ _ qq568 _ qq572)
     have qq575 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq570 (HeckeWeil.Money.payLeft _ _ _ qq551 _ qq574)
     have qq576 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050022580223996466738996537334273726924057476318771080000 423714158772081839689178647180318868613627904000000000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq577 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6620533730813778745143416362192482322087935979520000 (log 1)) _ qq576
     have qq578 := HeckeWeil.Money.payRight _ _ _ qq534 _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq577)
     have qq579 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payLeft _ _ _ qq573 _ qq578)
     let qq580 := qq544 + qq573 + qq551
     have qq581 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043968000000000 128 qq580 (qq534 + qq568 + qq573 + qq551) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq579
     have qq582 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq575 (HeckeWeil.Money.payNeg _ _ _ _ qq581)
     have qq583 := HeckeWeil.Money.payScale 9728000000000 340282366920938463463374607431768211456 (qq569 + qq38 + qq551) qq580 (qq28 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) qq582
     have qq584 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 22946769911000557130667081111359143728356786105016318580326399999999999999999999999999999999999999999999997955373960620117357986171071734566216372225280804511846172 1) _
       (HeckeWeil.Money.payLeaf 0 9728000000000 qq11)
     have qq585 := HeckeWeil.Money.payLeft _ _ _ qq568 _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq584)
     have qq586 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq585)
     have qq588 := HeckeWeil.Money.payLeaf 3310266865406889372571708181096241161043967989760000 3310266865406889372571708181096241161043967989760000 (log 1)
     have qq589 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050446294382768548578685715981454045792671104222771080000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq588
     have qq590 := HeckeWeil.Money.payRight _ _ _ qq15 _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq589)
     have qq591 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq590)
     have qq592 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050446294382768548578685715981454045792671104222771080000 6620533730813778745143416362192482322087935979520000
       (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq593 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1)) _ qq592
     have qq594 := HeckeWeil.Money.payRight _ _ _ qq15 _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq593)
     have qq595 := HeckeWeil.Money.payLeft _ _ _ qq551 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq594)
     let qq596 := qq15 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158750600000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1) + qq543) + qq38
     have qq597 := HeckeWeil.Money.payScale 3310266865406889372571708181096241161043967989760000 2
       (qq15 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050446294382768548578685715981454045792671104222771080000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1) + qq543) + qq38 + qq551) (qq596 + qq551) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq595
     have qq598 := HeckeWeil.Money.payRight _ _ _ qq51 _ (@HeckeWeil.Money.payRight 3310266865406889372571708181096241161043967989760000 _ qq60 qq55 _ (@HeckeWeil.Money.payLeft 3310266865406889372571708181096241161043967989760000 _ _ qq59 _
       (@HeckeWeil.Money.payLeaf 0 3310266865406889372571708181096241161043967989760000 _)))
     have qq599 := HeckeWeil.Money.payRight _ _ _ qq596 _ (HeckeWeil.Money.payLeft _ _ _ qq540 _ qq598)
     have qq600 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq610 := fun (qq601 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq602 : HeckeWeil.Money.scale 10000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq604 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq601 :);
       have qq605 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq602 :); have qq609 := (fun (qq603 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq607 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq606 qq603 :);
       have qq608 := (HeckeWeil.Money.stepTT _ _ _ qq604 (HeckeWeil.Money.stepTT _ _ _ qq605 qq607) :); (HeckeWeil.Money.crash _ qq608 :) :); (HeckeWeil.Money.refuteLt _ _ qq609 :)
     have qq611 := HeckeWeil.Money.protectCut _ qq610 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq612 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq600 2) HeckeWeil.Money.DB.onePos qq611
     have qq613 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq591 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq597 qq599) qq612
     have qq614 := HeckeWeil.Money.payRight _ _ _ qq596 _ (@HeckeWeil.Money.payRight 20480000 _ qq540 qq61 _ (@HeckeWeil.Money.payRight 20480000 qq79 qq519 qq72 _ (@HeckeWeil.Money.payRight 20480000 qq78 qq172 qq75 _
       (HeckeWeil.Money.payRight _ _ _ qq77 _ qq168))))
     let qq615 := qq596 + qq80
     have qq616 := HeckeWeil.Money.payScale 5000 4096 qq615 (qq596 + (qq61 + qq540)) (log (HeckeWeil.Money.NormLemma.qp 24 0)) qq614
     have qq617 := HeckeWeil.Money.payLeaf 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158750600000 95110000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq618 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1)) _ qq617
     have qq619 := HeckeWeil.Money.payRight _ _ _ qq15 _ (HeckeWeil.Money.payLeft _ _ _ qq543 _ qq618)
     have qq620 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq619)
     have qq621 := HeckeWeil.Money.payScale 5000 19022 qq615
       (qq15 + (HeckeWeil.Money.scale 33102668654068893725717081810962411610439679897599997951999999999999999999999999999999999999999999999999997050452914916499362357430859397816238274993192158845710000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 3310266865406889372571708181096241161043967989760000 (log 1) + qq543) + qq38 + qq80) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq620
     have qq622 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have qq623 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq616 qq621 qq622
     have qq628 := fun (qq1 : (¬qq3 ≤ 1 / ParamV.P u ^ 10000 :)) => have qq283 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq282 qq1) :); have qq284 := (HeckeWeil.Money.DB.mulLogP _ _
       (HeckeWeil.Money.stepLT _ _ _ qq256 qq283) :); have qq285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq245 qq255 (HeckeWeil.Money.weakenEq _ _ qq284) :); have qq298 := (HeckeWeil.Money.protectCut _ qq297
       (HeckeWeil.Money.stepLT _ _ _ qq256 qq283) :); have qq299 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq298) :); have qq300 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq254
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq288 qq292) qq299 :); have qq301 := (HeckeWeil.Money.stepLL _ _ _ qq241 (HeckeWeil.Money.stepLL _ _ _ qq285 qq300) :); have qq302 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq220 qq232) qq301 :); have qq303 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq114 qq156) (HeckeWeil.Money.stepLL _ _ _ qq202 qq302) :);
       have qq317 := (HeckeWeil.Money.protectCut _ qq316 qq298 (sqrt_nonneg qq21) :); have qq318 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq317) :);
       have qq319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq292 qq310 qq318 :); have qq343 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ qq340 qq317 qq342) (HeckeWeil.Money.weakenEq _ qq65 (ParamV.g_eq u)) :);
       have qq344 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq343) :); have qq345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq322 qq334 qq344 :); have qq363 := (HeckeWeil.Money.relax _ _
       (HeckeWeil.Money.protectCut _ qq340 qq317 qq342) :); have qq364 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq362 qq317 qq363) :); have qq365 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 20480000 _ _ _ qq41 (@HeckeWeil.Money.payLeft 20480000 _ qq321 qq332 qq41 (HeckeWeil.Money.payLeft _ _ _ qq252 _ qq308))) qq356 (HeckeWeil.Money.weakenEq _ _ qq364) :);
       have qq383 := (HeckeWeil.Money.stepLL _ _ _ qq363 (HeckeWeil.Money.weakenEq _ qq65 (ParamV.g_eq u)) :); have qq387 := (HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.protectCut _ qq382 qq383 qq386) :);
       have qq388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq370 qq376 (HeckeWeil.Money.flipEq _ _ qq387) :); have qq389 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq319 qq345) (HeckeWeil.Money.stepLL _ _ _ qq365 qq388) :);
       have qq432 := (HeckeWeil.Money.protectCut _ qq416 (HeckeWeil.Money.DB.rpLog _ _ _ qq417 qq418) (HeckeWeil.Money.protectCut _ qq424 qq343 qq425) qq431 :); have qq433 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ qq432) :); have qq434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq398 qq402 qq433 :); have qq481 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq434 qq449)
       (HeckeWeil.Money.stepTL _ _ _ qq463 qq480) :); have qq537 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ qq340 qq317 qq342) (HeckeWeil.Money.weakenEq _ qq65 (ParamV.g_eq u)) :);
       have qq538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ (@HeckeWeil.Money.payLeft 20480000 _ qq437 qq524 _ (@HeckeWeil.Money.payLeft 20480000 qq51 qq349 qq436 _ qq305))) qq536 qq537 :);
       have qq539 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq492 qq516) (HeckeWeil.Money.stepLL _ _ _ qq530 qq538) :); have qq548 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq541
       (HeckeWeil.Money.payRight _ _ _ qq545 _ qq542) (HeckeWeil.Money.DB.logPosLt _ _ qq547 qq283) :); have qq565 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq57) _ _ _
       (HeckeWeil.Money.Bridge.right qq11) qq432 qq564 :); have qq566 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq549 qq552 qq565 :); have qq587 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq583 qq586 (@HeckeWeil.Money.Bridge.tangent _ qq11 qq28
       (HeckeWeil.Money.Bridge.right qq11) 128 (HeckeWeil.Money.protectCut _ qq424 qq343 qq425)) :); have qq624 := (HeckeWeil.Money.stepLL _ _ _ qq587 (HeckeWeil.Money.stepLL _ _ _ qq613 qq623) :);
       have qq625 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq548 qq566) qq624 :); have qq626 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq389 qq481) (HeckeWeil.Money.stepLT _ _ _ qq539 qq625) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq303 qq626) :)
     exact Classical.byContradiction qq628)
  refine ⟨g, Edge.phi_gate T g (fun v => ?_), fun e => Edge.phi_gate T g (fun v => pointwise v e)⟩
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
                                                           let qq2 := ParamV.P u ^ 10000
                                                           let qq3 := ParamV.P u ^ 2000
                                                           let qq4 := log qq3
                                                           have qq5 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq4
                                                           let qq6 := qq3⁻¹
                                                           let qq7 := log qq6
                                                           let qq8 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq7
                                                           have qq9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq8 _ qq5)
                                                           let qq10 : ℝ := Nat.cast u.base.t
                                                           let qq11 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq10
                                                           let qq12 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq11
                                                           let qq13 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12
                                                           let qq14 := log (ParamV.P u)
                                                           let qq15 : ℝ := Nat.cast (Param.r u.base)
                                                           let qq16 := log qq15
                                                           let qq17 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq16 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           let qq18 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372480000 qq14 + qq17
                                                           have qq19 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payRight _ _ _ qq13 _ qq9)
                                                           let qq20 := log (ParamV.P u ^ 10000)
                                                           let qq21 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20
                                                           let qq22 := (ParamV.P u ^ 10000)⁻¹
                                                           let qq23 := log qq22
                                                           let qq24 := qq21 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq23
                                                           let qq25 := log (qq15 ^ 100)
                                                           let qq26 := HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq25
                                                           let qq27 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq16)
                                                           let qq28 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq14) + qq27
                                                           let qq29 := qq26 + qq28
                                                           let qq30 := qq24 + qq29
                                                           let qq31 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq10)
                                                           let qq32 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq31
                                                           let qq33 := qq32 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           let qq34 := log qq11
                                                           let qq35 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq34
                                                           let qq36 := log qq10
                                                           let qq37 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq36
                                                           let qq38 := qq37 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           let qq39 := qq35 + qq38
                                                           let qq40 := qq33 + qq39
                                                           let qq41 := qq30 + qq40
                                                           have qq42 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372480000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 qq14
                                                           have qq43 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq42
                                                           let qq44 := qq13 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + (HeckeWeil.Money.scale 0 qq4 + qq8))
                                                           have qq45 := HeckeWeil.Money.payLeft _ _ _ qq44 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq43)
                                                           let qq46 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 102084710076281539039012382229530463436799999999999999999999999999999999999999999999999999999999999132720970299136454417043284540222632389246976000 qq14 + qq17
                                                           have qq47 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 2000
                                                             (qq18 + qq44 + qq41) (qq46 + qq44 + qq41) qq14 (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq45)
                                                           have qq48 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 2000)
                                                           have qq49 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq19) qq47 qq48
                                                           have qq50 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq7
                                                           let qq51 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq4
                                                           have qq52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq50)
                                                           have qq53 := HeckeWeil.Money.payRight _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq13 _ qq52)
                                                           have qq54 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ qq4
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ qq41 qq4
                                                             (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq44 _ qq46 qq4
                                                             (HeckeWeil.Money.payRight _ _ _ qq13 _ qq9)))) (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq53) (HeckeWeil.Money.flipEq _ _ (log_inv qq3))
                                                           have qq55 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372480000 qq14
                                                           have qq56 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq55
                                                           let qq57 := qq51 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 qq7
                                                           let qq58 := qq13 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq57)
                                                           have qq59 := HeckeWeil.Money.payLeft _ _ _ qq58 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq56)
                                                           let qq60 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 qq14
                                                           let qq61 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq60
                                                           let qq62 := qq61 + qq17 + qq58
                                                           have qq63 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 10000
                                                             (qq62 + qq41) (qq46 + qq58 + qq41) qq14 (HeckeWeil.Money.payLeft _ _ _ qq41 _ qq59)
                                                           have qq64 := HeckeWeil.Money.payLeft _ _ _ qq40 _
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq24 _ qq29 qq20
                                                             (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq21 _ _ qq20
                                                             (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20)))
                                                           have qq65 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 10000)
                                                           have qq66 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq63 (HeckeWeil.Money.payRight _ _ _ qq62 _ qq64) qq65
                                                           have qq67 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq23
                                                           have qq68 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 qq20) _ qq67
                                                           have qq69 := HeckeWeil.Money.payLeft _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq68)
                                                           have qq70 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq20
                                                           let qq71 := HeckeWeil.Money.scale 0 qq23
                                                           have qq72 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq70)
                                                           have qq73 := HeckeWeil.Money.payRight _ _ _ qq62 _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq72)
                                                           have qq74 := HeckeWeil.Money.weakenEq _ _ (log_inv (ParamV.P u ^ 10000 :))
                                                           have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq69) (HeckeWeil.Money.payNeg _ _ _ _ qq73) qq74
                                                           have qq76 := HeckeWeil.Money.payLeft _ _ _ qq58 _
                                                             (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 _ qq17 qq61 qq16
                                                             (@HeckeWeil.Money.payLeft 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 _ _ _ qq16
                                                             (@HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq16)))
                                                           let qq77 := qq21 + qq71
                                                           let qq78 := qq77 + qq29
                                                           let qq79 := qq78 + qq40
                                                           let qq80 := HeckeWeil.Money.scale 0 qq16
                                                           let qq81 := qq80 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           let qq82 := qq61 + qq81 + qq58
                                                           have qq83 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 100
                                                             (qq82 + qq79) (qq62 + qq79) qq16 (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq76)
                                                           have qq84 := HeckeWeil.Money.payLeft _ _ _ qq40 _
                                                             (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq29 _ qq77 qq25
                                                             (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq26 _ qq28 qq25
                                                             (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq25)))
                                                           have qq85 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq15 100)
                                                           have qq86 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq83 (HeckeWeil.Money.payRight _ _ _ qq82 _ qq84) qq85
                                                           have qq87 := HeckeWeil.Money.stepLL _ _ _ qq66 (HeckeWeil.Money.stepLL _ _ _ qq75 qq86)
                                                           have qq88 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq49 qq54) qq87
                                                           have qq89 := HeckeWeil.Money.payLeft _ _ _ qq58 _
                                                             (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq61 qq81 _
                                                             (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq60 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                           let qq90 := qq77 + (HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518995964534 qq25 + qq28)
                                                           let qq91 := qq90 + qq40
                                                           let qq92 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq60
                                                           let qq93 := qq92 + qq81
                                                           let qq94 := qq93 + qq58
                                                           let qq95 := qq94 + qq91
                                                           have qq96 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq95
                                                             (qq82 + qq91) 1 (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq89)
                                                           have qq97 := HeckeWeil.Money.payLeft _ _ _ qq58 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq81 _ qq92 _
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq80 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           have qq98 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq95 (qq92 + (qq80 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq58 + qq91)
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq97)
                                                           have qq99 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq96 qq98 (@HeckeWeil.Money.flipEq _ _
                                                             (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                           have qq100 := HeckeWeil.Money.payRight _ _ _ qq33 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq38 _ qq35 _
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq37 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           have qq101 := HeckeWeil.Money.payRight _ _ _ qq94 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq100)
                                                           have qq102 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq91 _ qq97) qq101 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                                           have qq103 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                                                           have qq104 := HeckeWeil.Money.payRight _ _ _ qq13 _ (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq103)
                                                           let qq105 := qq35 + (qq37 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                           let qq106 := qq90 + (qq33 + qq105)
                                                           have qq107 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq104)
                                                           have qq108 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) qq107 (HeckeWeil.Money.flipEq _ _ log_one)
                                                           have qq109 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq11
                                                           have qq110 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq109
                                                           let qq111 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq57
                                                           have qq112 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payLeft _ _ _ qq111 _ qq110)
                                                           have qq113 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq31
                                                           have qq114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq113
                                                           have qq115 := HeckeWeil.Money.payRight _ _ _ qq90 _ (HeckeWeil.Money.payLeft _ _ _ qq105 _ qq114)
                                                           let qq116 := HeckeWeil.Money.scale 0 qq11
                                                           let qq117 := qq93 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq116 + qq111)
                                                           have qq118 := HeckeWeil.Money.NormLemma.ticomm qq10 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq119 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have qq120 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119)
                                                           have qq121 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq112) (HeckeWeil.Money.payRight _ _ _ qq117 _ qq115) qq120
                                                           have qq122 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           let qq123 := HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999999999999999999999999999999999999999999999999999884362796039884860588939104605363017651899596453400 qq31
                                                           let qq124 := HeckeWeil.Money.scale 0 qq36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have qq125 := HeckeWeil.Money.payLeft _ _ _ (qq35 + qq124) _ (HeckeWeil.Money.payRight _ _ _ qq123 _ qq122)
                                                           have qq126 := HeckeWeil.Money.payRight _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq125)
                                                           have qq127 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq36
                                                           have qq128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq127
                                                           have qq129 := HeckeWeil.Money.payRight _ _ _ (qq123 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                             (HeckeWeil.Money.payRight _ _ _ qq35 _ qq128)
                                                           have qq130 := HeckeWeil.Money.payRight _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq129)
                                                           have qq131 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq34
                                                           let qq132 := qq123 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           have qq133 := HeckeWeil.Money.payRight _ _ _ qq132 _ (HeckeWeil.Money.payLeft _ _ _ qq124 _ qq131)
                                                           have qq134 := HeckeWeil.Money.payRight _ _ _ qq117 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq133)
                                                           have qq143 := fun (qq135 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq136 : HeckeWeil.Money.scale 10000 (log
                                                             (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq138 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                             (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq135 :); have qq139 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                             (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                             (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq136 :); have qq142 := (fun (qq137 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq140 := (HeckeWeil.Money.stepTL _ _ _ qq139
                                                             (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq137) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq138 qq140) :) :); (HeckeWeil.Money.refuteLe _ _ qq142 :)
                                                           have qq144 := HeckeWeil.Money.protectCut _ qq143 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                           have qq145 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                           have qq146 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                             (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                             (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                           have qq147 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq146
                                                           have qq148 := HeckeWeil.Money.NormLemma.tr _ _ _ qq147 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                           have qq149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq148
                                                           have qq150 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq149) (HeckeWeil.Money.NormLemma.rr qq10)
                                                           have qq151 := HeckeWeil.Money.Translate.yes _ _ qq150 (Param.t_big u.base)
                                                           have qq152 := HeckeWeil.Money.DB.mulPP _ _ qq144 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq151)
                                                           have qq153 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq152)
                                                           have qq154 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq126 qq130) qq134 qq153
                                                           have qq155 := HeckeWeil.Money.stepLL _ _ _ qq108 (HeckeWeil.Money.stepLL _ _ _ qq121 qq154)
                                                           have qq156 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq99 qq102) qq155
                                                           have qq157 := HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq158 := HeckeWeil.Money.payLeft _ _ _ qq111 _ (HeckeWeil.Money.payLeft _ _ _ qq116 _ qq157)
                                                           let qq159 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq34
                                                           let qq160 := qq90 + (qq132 + (qq159 + qq124))
                                                           have qq161 := HeckeWeil.Money.payLeft _ _ _ qq160 _ (HeckeWeil.Money.payRight _ _ _ qq93 _ qq158)
                                                           let qq162 := HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq116 + qq111
                                                           let qq163 := qq93 + qq162 + qq160
                                                           have qq164 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq163
                                                             (qq117 + qq160) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq161
                                                           have qq165 := HeckeWeil.Money.payLeft _ _ _ qq162 _
                                                             (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 qq92 _ qq81 _
                                                             (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ qq60 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
                                                           let qq166 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq60
                                                           let qq167 := qq166 + qq81 + qq162
                                                           have qq168 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq163
                                                             (qq167 + qq160) 1 (HeckeWeil.Money.payLeft _ _ _ qq160 _ qq165)
                                                           have qq169 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq164 qq168 HeckeWeil.Money.LogConst.upper
                                                           have qq170 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                           have qq171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq36) _ qq170
                                                           have qq172 := HeckeWeil.Money.payRight _ _ _ qq132 _ (HeckeWeil.Money.payRight _ _ _ qq159 _ qq171)
                                                           have qq173 := HeckeWeil.Money.payRight _ _ _ qq167 _ (HeckeWeil.Money.payRight _ _ _ qq90 _ qq172)
                                                           have qq174 := HeckeWeil.Money.payRight _ _ _ qq90 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq132 qq36
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq38 qq159 qq36 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq37 _ qq36 qq127)))
                                                           have qq175 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq173 (HeckeWeil.Money.payRight _ _ _ qq167 _ qq174) (@HeckeWeil.Money.DB.logPosLe _ qq10 (@exp_pos _) qq151)
                                                           have qq176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq113
                                                           let qq177 := qq159 + qq38
                                                           have qq178 := HeckeWeil.Money.payRight _ _ _ qq90 _ (HeckeWeil.Money.payLeft _ _ _ qq177 _ qq176)
                                                           have qq179 := HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 qq16
                                                           have qq180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                             (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq179
                                                           have qq181 := HeckeWeil.Money.payLeft _ _ _ qq162 _ (HeckeWeil.Money.payRight _ _ _ qq166 _ qq180)
                                                           let qq182 := qq32 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           let qq183 := qq182 + qq177
                                                           have qq184 := HeckeWeil.Money.payLeft _ _ _ (qq90 + qq183) _ qq181
                                                           have qq185 := HeckeWeil.Money.DB.rpPos _ qq10 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                           have qq186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                             (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq10 qq10 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq10)))
                                                           have qq187 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq15) qq186
                                                           have qq188 := HeckeWeil.Money.Translate.yes _ _ qq187 (Param.r_eq u.base)
                                                           have qq189 := HeckeWeil.Money.DB.logPosLe _ _ qq185 (HeckeWeil.Money.flipEq _ _ qq188)
                                                           have qq190 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq167 _ qq178) qq184 qq189
                                                           have qq191 := HeckeWeil.Money.payLeft _ _ _ qq183 _
                                                             (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq29 _ qq77 qq25
                                                             (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq26 _ qq28 qq25
                                                             (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq25)))
                                                           have qq192 := HeckeWeil.Money.payRight _ _ _ (qq166 + qq17 + qq162) _ qq191
                                                           have qq193 := HeckeWeil.Money.payLeft _ _ _ qq162 _
                                                             (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq166 _ qq17 qq14
                                                             (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq60 _ _ qq14
                                                             (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497982267 qq14)))
                                                           let qq194 := qq78 + qq183
                                                           have qq195 := HeckeWeil.Money.stepTL _ _ _ qq185 (HeckeWeil.Money.flipEq _ _ qq188)
                                                           have qq196 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                                                             (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ qq15 qq15 _ _ (HeckeWeil.Money.NormLemma.rr qq15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                             (@HeckeWeil.Money.NormLemma.rpnat qq15 99))
                                                           have qq197 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq196 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                           have qq198 := HeckeWeil.Money.Translate.yes _ _ qq197 (@And.left _ _ (@ParamV.P_bounds u))
                                                           have qq199 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq195) qq198
                                                           have qq200 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq192 (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq193) qq199
                                                           have qq201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq109
                                                           let qq202 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372478267 qq14
                                                           let qq203 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq202 + qq17
                                                           have qq204 := HeckeWeil.Money.payRight _ _ _ qq203 _ (HeckeWeil.Money.payLeft _ _ _ qq111 _ qq201)
                                                           have qq205 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payZero 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825949798226700 _)
                                                             (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq204) qq152
                                                           have qq206 := HeckeWeil.Money.stepLT _ _ _ qq190 (HeckeWeil.Money.stepLT _ _ _ qq200 qq205)
                                                           have qq207 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq169 qq175) qq206
                                                           have qq208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq50)
                                                           let qq209 := HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12
                                                           have qq210 := HeckeWeil.Money.payRight _ _ _ qq203 _ (HeckeWeil.Money.payRight _ _ _ qq209 _ qq208)
                                                           have qq211 := HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           let qq212 := qq51 + qq8
                                                           let qq213 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq212
                                                           have qq214 := HeckeWeil.Money.payLeft _ _ _ qq213 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq211)
                                                           have qq215 := HeckeWeil.Money.payLeft _ _ _ qq194 _ (HeckeWeil.Money.payRight _ _ _ qq203 _ qq214)
                                                           let qq216 := qq203 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12 + qq213)
                                                           have qq217 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1
                                                             (qq203 + (qq209 + qq213) + qq194) (qq216 + qq194) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq215
                                                           have qq218 := HeckeWeil.Money.payLeft _ _ _ qq29 _
                                                             (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq71 _ qq21 qq23 qq67)
                                                           have qq219 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq218)
                                                           have qq220 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq22) 1
                                                           have qq221 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq195) qq198
                                                           have qq222 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq3) (HeckeWeil.Money.DB.evenPos _ 2000 qq221)
                                                           let qq224 := qq22 + qq22
                                                           let qq227 := HeckeWeil.Money.scale 2 qq22
                                                           let qq228 := HeckeWeil.Money.scale 1 qq6
                                                           have qq229 := HeckeWeil.Money.payLeft _ _ _ qq228 _ (HeckeWeil.Money.payLeaf 0 1 qq224)
                                                           let qq230 := HeckeWeil.Money.scale 0 qq224
                                                           let qq231 := qq230 + qq228
                                                           have qq232 := HeckeWeil.Money.payLeft _ _ _ qq231 _ (HeckeWeil.Money.payLeaf 2 1 qq22)
                                                           have qq233 := HeckeWeil.Money.payLeft _ _ _ qq231 _ (HeckeWeil.Money.payLeaf 3 1 qq22)
                                                           have qq235 := HeckeWeil.Money.payRight _ _ _ qq230 _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                                                           let qq236 := HeckeWeil.Money.scale 0 qq6
                                                           let qq237 := HeckeWeil.Money.scale 4 qq22
                                                           have qq238 := HeckeWeil.Money.payRight 1 (qq230 + qq236) qq231 qq237 qq6 qq235
                                                           have qq239 := HeckeWeil.Money.payLeft _ _ _ qq236 _ (HeckeWeil.Money.payLeaf 0 1 qq224)
                                                           let qq241 := HeckeWeil.Money.scale 1 qq224
                                                           let qq242 := qq241 + qq236
                                                           have qq243 := HeckeWeil.Money.payScale 1 2 (qq227 + qq242) (qq237 + qq242) qq22 (@HeckeWeil.Money.payLeft 2 qq227 qq237 _ qq22 (@HeckeWeil.Money.payLeaf 2 2 qq22))
                                                           have qq244 := HeckeWeil.Money.payRight _ _ _ qq241 _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                                                           have qq245 := HeckeWeil.Money.payRight 1 qq242 (qq241 + qq228) qq227 qq6 qq244
                                                           have qq249 := fun (qq223 : qq224 = qq224) (qq225 : qq6 < qq224) => have qq234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq227 _ qq229)
                                                             (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq232 qq233) (HeckeWeil.Money.weakenEq _ _ qq223) :); have qq240 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq238
                                                             (HeckeWeil.Money.payRight _ _ _ qq237 _ qq239) qq225 :); have qq248 := (fun (qq226 : qq227 ≤ qq6) => have qq246 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq243 qq245 qq226 :);
                                                             have qq247 := (HeckeWeil.Money.stepLT _ _ _ qq234 (HeckeWeil.Money.stepTL _ _ _ qq240 qq246) :); (HeckeWeil.Money.crash _ qq247 :) :); (HeckeWeil.Money.refuteLe _ _ qq248 :)
                                                           have qq250 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 10000
                                                           have qq251 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 9999)
                                                           have qq252 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 9999
                                                           have qq253 := HeckeWeil.Money.NormLemma.tr _ _ _ qq250 (HeckeWeil.Money.NormLemma.tr _ _ _ qq251 qq252)
                                                           have qq254 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq253)
                                                           have qq255 := HeckeWeil.Money.NormLemma.tr _ _ _ qq254 (HeckeWeil.Money.NormLemma.ti1' qq22)
                                                           have qq256 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 qq2) qq255
                                                           have qq257 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq256 qq256
                                                           have qq258 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 2000 :)
                                                           have qq259 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2000
                                                           have qq260 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                           have qq261 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
                                                           have qq262 := HeckeWeil.Money.NormLemma.tr _ _ _ qq259 (HeckeWeil.Money.NormLemma.tr _ _ _ qq260 qq261)
                                                           have qq263 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq262)
                                                           have qq264 := HeckeWeil.Money.NormLemma.tr _ _ _ qq263 (HeckeWeil.Money.NormLemma.ti1' qq6)
                                                           have qq265 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq257 (HeckeWeil.Money.NormLemma.tr _ _ _ qq258 qq264)
                                                           have qq270 := HeckeWeil.Money.payRight _ _ _ qq216 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq183 qq30 qq34
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq39 qq177 qq182 qq34
                                                             (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq35 qq159 qq38 qq34 qq131)))
                                                           have qq271 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq28 _ qq26 _
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq27 _ _ _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           let qq272 := qq182 + qq39
                                                           have qq273 := HeckeWeil.Money.payRight _ _ _ qq216 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq271)
                                                           have qq277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq31) _ (HeckeWeil.Money.payLeaf 0 1 qq11)
                                                           have qq278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq277
                                                           have qq279 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ (@HeckeWeil.Money.payRight 1 _ _ qq116 qq31 (@HeckeWeil.Money.payLeaf 1 1 qq31))
                                                           have qq284 := fun (qq274 : qq31 = qq11) (qq275 : qq31 ≤ qq16) => have qq280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq278 qq279 (HeckeWeil.Money.flipEq _ _ qq274) :);
                                                             have qq283 := (fun (qq276 : qq16 < qq11) => have qq281 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq31 qq16 qq279 (@HeckeWeil.Money.payLeft 1 _ _ _ qq16
                                                             (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq275) (@HeckeWeil.Money.payLt 0 _ _ _ qq16 qq11 (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq278 qq276) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq280 qq281) :) :); (HeckeWeil.Money.refuteLt _ _ qq283 :)
                                                           have qq285 := HeckeWeil.Money.protectCut _ qq284 (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119) qq189
                                                           have qq286 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq11) _ _ _ (HeckeWeil.Money.Bridge.right qq16) qq152 qq285
                                                           have qq287 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq270 qq273 qq286
                                                           have qq288 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq289 := HeckeWeil.Money.payLeft _ _ _ qq213 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq288)
                                                           let qq290 := qq30 + qq272
                                                           have qq291 := HeckeWeil.Money.payLeft _ _ _ qq290 _ (HeckeWeil.Money.payRight _ _ _ qq203 _ qq289)
                                                           let qq292 := qq203 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12 + qq213)
                                                           have qq293 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (qq292 + qq290) (qq216 + qq290) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq291
                                                           have qq294 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq28 _ qq26 _
                                                             (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq27 _
                                                             (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                           have qq295 := HeckeWeil.Money.payRight _ _ _ qq292 _ (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq294)
                                                           let qq297 := HeckeWeil.Money.NormLemma.qp 99 0 * qq16
                                                           have qq301 := fun (qq296 : 0 < qq297) => have qq300 := (fun (qq298 : qq16 ≤ 0) => have qq299 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq16) qq298 :);
                                                             (HeckeWeil.Money.absurdLe _ _ qq299 qq296 :) :); (HeckeWeil.Money.refuteLe _ _ qq300 :)
                                                           let qq303 := HeckeWeil.Money.scale 1 qq297
                                                           let qq304 := HeckeWeil.Money.scale 100 qq16
                                                           let qq309 := HeckeWeil.Money.scale 100 qq31
                                                           let qq310 := HeckeWeil.Money.scale 100 qq11 + qq309
                                                           let qq311 := qq80 + qq303 + qq310
                                                           have qq312 := HeckeWeil.Money.payScale 1 100 qq311 (qq304 + qq303 + qq310) qq16 (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payLeft 100 qq80 qq304 qq303 qq16
                                                             (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                           let qq313 := qq80 + HeckeWeil.Money.scale 2 qq297
                                                           have qq314 := HeckeWeil.Money.payScale 1 1 qq311 (qq313 + qq310) qq297 (@HeckeWeil.Money.payLeft 1 _ _ qq310 qq297 (@HeckeWeil.Money.payRight 1 qq303 _ qq80 qq297
                                                             (@HeckeWeil.Money.payLeaf 1 1 qq297)))
                                                           have qq316 := HeckeWeil.Money.payLeft _ _ _ qq309 _ (HeckeWeil.Money.payLeaf 0 100 qq11)
                                                           have qq317 := HeckeWeil.Money.payRight _ _ _ qq313 _ (@HeckeWeil.Money.payRight 100 qq309 _ qq116 qq31 (@HeckeWeil.Money.payLeaf 100 100 qq31))
                                                           have qq324 := fun (qq302 : qq303 = qq304) (qq305 : qq31 = qq11) (qq306 : qq31 ≤ qq16) (qq307 : 0 < qq11) => have qq315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq312 qq314
                                                             (HeckeWeil.Money.flipEq _ _ qq302) :); have qq318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq313 _ qq316) qq317 (HeckeWeil.Money.flipEq _ _ qq305) :);
                                                             have qq319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq317 (@HeckeWeil.Money.payLeft 100 qq313 _ _ qq16 (@HeckeWeil.Money.payLeft 100 qq80 qq304 _ qq16
                                                             (@HeckeWeil.Money.payLeaf 0 100 qq16))) qq306 :); have qq323 := (fun (qq308 : qq297 ≤ 0) => have qq320 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payLeft 1 _ _ qq310 qq297 (@HeckeWeil.Money.payRight 1 qq303 _ qq304 qq297 (@HeckeWeil.Money.payLeaf 1 1 qq297))) (@HeckeWeil.Money.payZero 1 _) qq308 :);
                                                             have qq321 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ qq11 (@HeckeWeil.Money.payZero 100 _)
                                                             (@HeckeWeil.Money.payRight 100 _ qq310 _ qq11 qq316) qq307) qq320 :); have qq322 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq315 qq318)
                                                             (HeckeWeil.Money.stepLT _ _ _ qq319 qq321) :); (HeckeWeil.Money.crash _ qq322 :) :); (HeckeWeil.Money.refuteLe _ _ qq323 :)
                                                           have qq325 := HeckeWeil.Money.protectCut _ qq324 (HeckeWeil.Money.DB.mulScale 99 0 qq16) (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119) qq189 qq152
                                                           let qq332 := HeckeWeil.Money.scale 1 qq14
                                                           let qq333 := qq332 + qq80
                                                           let qq334 := HeckeWeil.Money.scale 36 qq11
                                                           let qq335 := HeckeWeil.Money.scale 1 qq25
                                                           let qq336 := HeckeWeil.Money.scale 36 qq31
                                                           let qq337 := qq335 + qq336
                                                           let qq338 := qq334 + qq337
                                                           let qq339 := qq332 + qq304
                                                           let qq340 := qq339 + qq338
                                                           have qq341 := HeckeWeil.Money.payScale 1 100 (qq333 + qq338) qq340 qq16 (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payRight 100 qq80 qq304 _ qq16
                                                             (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                           have qq342 := HeckeWeil.Money.payLeft _ _ _ qq336 _ (HeckeWeil.Money.payLeaf 1 1 qq25)
                                                           have qq343 := HeckeWeil.Money.payRight _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq334 _ qq342)
                                                           let qq345 := HeckeWeil.Money.scale 2 qq25
                                                           have qq346 := HeckeWeil.Money.payRight _ _ _ qq345 _ (HeckeWeil.Money.payLeaf 36 36 qq31)
                                                           have qq347 := HeckeWeil.Money.payRight _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq346)
                                                           let qq351 := HeckeWeil.Money.scale 36 qq16
                                                           let qq352 := qq332 + qq351
                                                           have qq353 := HeckeWeil.Money.payRight _ _ _ qq352 _ (@HeckeWeil.Money.payRight 1 qq337 _ qq116 qq25 qq342)
                                                           have qq354 := HeckeWeil.Money.payLeft _ _ _ qq351 _ (HeckeWeil.Money.payLeaf 1 1 qq14)
                                                           let qq355 := qq116 + qq337
                                                           let qq357 := HeckeWeil.Money.scale 2 qq14 + qq351
                                                           have qq358 := HeckeWeil.Money.payLeft _ _ _ qq337 _ (HeckeWeil.Money.payLeaf 0 36 qq11)
                                                           have qq359 := HeckeWeil.Money.payRight 36 qq355 qq338 qq357 qq11 qq358
                                                           have qq361 := HeckeWeil.Money.payRight _ _ _ qq332 _ (HeckeWeil.Money.payLeaf 36 64 qq16)
                                                           have qq362 := HeckeWeil.Money.payScale 1 64 (qq352 + qq338) qq340 qq16 (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq361)
                                                           have qq367 := fun (qq326 : qq25 = qq304) (qq327 : qq31 = qq11) (qq328 : qq31 ≤ qq16) (qq329 : qq25 ≤ qq14) (qq330 : 0 < qq11) =>
                                                             have qq344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq341 qq343 (HeckeWeil.Money.flipEq _ _ qq326) :); have qq348 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 36 _ _ qq333 qq11 (@HeckeWeil.Money.payLeft 36 qq116 qq334 _ qq11 (@HeckeWeil.Money.payLeaf 0 36 qq11))) qq347 (HeckeWeil.Money.flipEq _ _ qq327) :);
                                                             have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq347 (@HeckeWeil.Money.payLeft 36 qq333 _ _ qq16 (@HeckeWeil.Money.payRight 36 qq80 _ qq332 qq16
                                                             (@HeckeWeil.Money.payLeaf 0 36 qq16))) qq328 :); have qq350 := (HeckeWeil.Money.stepLL _ _ _ qq344 (HeckeWeil.Money.stepLL _ _ _ qq348 qq349) :);
                                                             have qq356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq353 (HeckeWeil.Money.payLeft _ _ _ qq355 _ qq354) qq329 :); have qq360 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                             (HeckeWeil.Money.payZero 36 (qq357 + qq355)) qq359 qq330 :); have qq366 := (fun (qq331 : qq14 ≤ HeckeWeil.Money.scale 64 qq16) => have qq363 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq338 _ qq354) qq362 qq331 :); have qq364 := (HeckeWeil.Money.stepLT _ _ _ qq356 (HeckeWeil.Money.stepTL _ _ _ qq360 qq363) :);
                                                             (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq350 qq364) :) :); (HeckeWeil.Money.refuteLe _ _ qq366 :)
                                                           have qq368 := HeckeWeil.Money.protectCut _ qq367 (HeckeWeil.Money.DB.powLog qq15 100) (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119) qq189 qq199 qq152
                                                           have qq369 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq16) _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 _ (HeckeWeil.Money.Bridge.right qq16) 6) _ _ _
                                                             (HeckeWeil.Money.Bridge.right qq14) (HeckeWeil.Money.protectCut _ qq301 qq325) qq368
                                                           have qq370 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq293 qq273) qq295 qq369
                                                           have qq371 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                           have qq372 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq202 _ qq371)
                                                           let qq373 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq12
                                                           let qq374 := qq373 + qq213
                                                           let qq375 := qq24 + (qq26 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log qq14) + qq27)) + qq272
                                                           have qq376 := HeckeWeil.Money.payLeft _ _ _ qq375 _ (HeckeWeil.Money.payLeft _ _ _ qq374 _ qq372)
                                                           have qq377 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq290 _ _ _
                                                             (HeckeWeil.Money.payLeft _ _ _ qq272 _ qq294)) qq376
                                                           have qq378 := HeckeWeil.Money.payRight _ _ _ qq203 _ (@HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ qq373 qq213 _
                                                             (@HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ qq12 _
                                                             (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744 _)))
                                                           let qq379 := qq292 + qq375
                                                           have qq380 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq379 (qq203 + qq374 + qq375) (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                             (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq378)
                                                           have qq381 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq377 (HeckeWeil.Money.payNeg _ _ _ _ qq380)
                                                           have qq382 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq202 + qq17 + qq374 + qq290) qq379
                                                             (log qq14 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) qq381
                                                           have qq383 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372478267 1733 qq14
                                                           have qq384 := HeckeWeil.Money.payRight _ _ _
                                                             (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq383
                                                           have qq385 := HeckeWeil.Money.payLeft _ _ _ qq374 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq384)
                                                           let qq392 := HeckeWeil.Money.scale 68 qq31
                                                           let qq393 := qq335 + qq392
                                                           let qq394 := HeckeWeil.Money.scale 68 qq11 + qq393
                                                           let qq395 := qq339 + qq394
                                                           have qq396 := HeckeWeil.Money.payScale 1 100 (qq333 + qq394) qq395 qq16 (@HeckeWeil.Money.payLeft 100 qq333 qq339 _ qq16 (@HeckeWeil.Money.payRight 100 qq80 qq304 qq332 qq16
                                                             (@HeckeWeil.Money.payLeaf 0 100 qq16)))
                                                           have qq398 := HeckeWeil.Money.payRight _ _ _ qq345 _ (HeckeWeil.Money.payLeaf 68 68 qq31)
                                                           have qq399 := HeckeWeil.Money.payRight _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq398)
                                                           have qq403 := HeckeWeil.Money.payLeft _ _ _ qq392 _ (HeckeWeil.Money.payLeaf 1 1 qq25)
                                                           have qq404 := HeckeWeil.Money.payRight 1 qq393 (qq345 + qq392) qq116 qq25 qq403
                                                           let qq405 := HeckeWeil.Money.scale 68 qq16
                                                           let qq406 := qq332 + qq405
                                                           have qq407 := HeckeWeil.Money.payLeft _ _ _ qq405 _ (HeckeWeil.Money.payLeaf 1 1 qq14)
                                                           let qq408 := qq116 + qq393
                                                           let qq410 := HeckeWeil.Money.scale 2 qq14 + qq405
                                                           have qq411 := HeckeWeil.Money.payLeft _ _ _ qq393 _ (HeckeWeil.Money.payLeaf 0 68 qq11)
                                                           have qq413 := HeckeWeil.Money.payRight _ _ _ qq332 _ (HeckeWeil.Money.payLeaf 68 32 qq16)
                                                           have qq414 := HeckeWeil.Money.payScale 1 32 (qq406 + qq394) qq395 qq16 (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq413)
                                                           have qq419 := fun (qq386 : qq25 = qq304) (qq387 : qq31 = qq11) (qq388 : qq31 ≤ qq16) (qq389 : qq25 ≤ qq14) (qq390 : 0 < qq11) =>
                                                             have qq397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq396 (@HeckeWeil.Money.payRight 1 qq394 _ qq333 qq25 (@HeckeWeil.Money.payRight 1 qq393 _ _ qq25
                                                             (@HeckeWeil.Money.payLeft 1 qq335 qq345 qq392 qq25 (HeckeWeil.Money.payLeaf 1 1 qq25)))) (HeckeWeil.Money.flipEq _ _ qq386) :); have qq400 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 68 _ _ qq333 qq11 (@HeckeWeil.Money.payLeft 68 qq116 _ _ qq11 (@HeckeWeil.Money.payLeaf 0 68 qq11))) qq399 (HeckeWeil.Money.flipEq _ _ qq387) :);
                                                             have qq401 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq399 (@HeckeWeil.Money.payLeft 68 qq333 _ _ qq16 (@HeckeWeil.Money.payRight 68 qq80 _ qq332 qq16
                                                             (@HeckeWeil.Money.payLeaf 0 68 qq16))) qq388 :); have qq402 := (HeckeWeil.Money.stepLL _ _ _ qq397 (HeckeWeil.Money.stepLL _ _ _ qq400 qq401) :);
                                                             have qq409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq406 _ qq404) (HeckeWeil.Money.payLeft _ _ _ qq408 _ qq407) qq389 :);
                                                             have qq412 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 68 (qq410 + qq408)) (HeckeWeil.Money.payRight _ _ _ qq410 _ qq411) qq390 :); have qq418 := (fun
                                                             (qq391 : qq14 < HeckeWeil.Money.scale 32 qq16) => have qq415 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq407) qq414 qq391 :);
                                                             have qq416 := (HeckeWeil.Money.stepLT _ _ _ qq409 (HeckeWeil.Money.stepTT _ _ _ qq412 qq415) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq402 qq416) :) :);
                                                             (HeckeWeil.Money.refuteLt _ _ qq418 :)
                                                           have qq420 := HeckeWeil.Money.protectCut _ qq419 (HeckeWeil.Money.DB.powLog qq15 100) (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119) qq189 qq199 qq152
                                                           have qq421 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 qq16) _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 _ (HeckeWeil.Money.Bridge.right qq16) 5) _ _ _
                                                             (HeckeWeil.Money.Bridge.right qq14) (HeckeWeil.Money.protectCut _ qq301 qq325) qq420
                                                           have qq422 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right qq14) 128 qq421
                                                           have qq423 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq382 (HeckeWeil.Money.payLeft _ _ _ qq290 _ qq385) qq422
                                                           have qq424 := HeckeWeil.Money.payLeft _ _ _ qq290 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq374 qq18 _
                                                             (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq213 qq373 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq212 _ qq103)))
                                                           have qq425 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
                                                             (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           let qq426 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq212
                                                           have qq427 := HeckeWeil.Money.payLeft _ _ _ qq426 _ (HeckeWeil.Money.payLeft _ _ _ qq12 _ qq425)
                                                           have qq428 := HeckeWeil.Money.payLeft _ _ _ qq290 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq427)
                                                           let qq429 := qq18 + (qq13 + qq426)
                                                           have qq430 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq18 + (qq373 + qq426) + qq290) (qq429 + qq290) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq428
                                                           have qq431 := HeckeWeil.Money.payLeft _ _ _ qq39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq32 _ qq122)
                                                           have qq432 := HeckeWeil.Money.payRight _ _ _ qq429 _ (HeckeWeil.Money.payRight _ _ _ qq30 _ qq431)
                                                           have qq433 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           let qq446 := HeckeWeil.Money.scale 17724 qq20
                                                           let qq447 := HeckeWeil.Money.scale 17724 qq7 + qq446
                                                           have qq448 := HeckeWeil.Money.payLeft _ _ _ qq447 _ (HeckeWeil.Money.payLeaf 0 17724 qq4)
                                                           let qq449 := HeckeWeil.Money.scale 14179200000 qq31
                                                           let qq450 := HeckeWeil.Money.scale 141792000 qq25 + qq449
                                                           let qq451 := HeckeWeil.Money.scale 17724 qq23 + qq450
                                                           let qq452 := HeckeWeil.Money.scale 14179200000 qq16
                                                           let qq453 := HeckeWeil.Money.scale 14179200000 qq11
                                                           let qq454 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq453
                                                           let qq455 := qq452 + qq454
                                                           let qq456 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 177240000 qq14 + qq455
                                                           have qq457 := HeckeWeil.Money.payRight _ _ _ qq456 _ (HeckeWeil.Money.payLeft _ _ _ qq451 _ qq448)
                                                           have qq458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 177240000 35448000 qq14)
                                                           let qq459 := HeckeWeil.Money.scale 0 qq4 + qq447 + qq451
                                                           have qq460 := HeckeWeil.Money.payLeft _ _ _ qq459 _ (HeckeWeil.Money.payLeft _ _ _ qq455 _ qq458)
                                                           let qq461 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 212688000 qq14 + qq455
                                                           have qq462 := HeckeWeil.Money.payScale 17724 2000 (qq456 + qq459) (qq461 + qq459) qq14 qq460
                                                           have qq464 := HeckeWeil.Money.payLeft _ _ _ qq446 _ (HeckeWeil.Money.payLeaf 17724 17724 qq7)
                                                           let qq465 := HeckeWeil.Money.scale 17724 qq4
                                                           have qq466 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payRight _ _ _ qq465 _ qq464)
                                                           have qq468 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 35448000 177240000 qq14)
                                                           let qq469 := HeckeWeil.Money.scale 35448 qq7
                                                           let qq470 := qq469 + qq446
                                                           let qq471 := qq465 + qq470
                                                           let qq472 := qq471 + qq451
                                                           have qq473 := HeckeWeil.Money.payLeft _ _ _ qq472 _ (HeckeWeil.Money.payLeft _ _ _ qq455 _ qq468)
                                                           let qq474 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 35448000 qq14
                                                           let qq475 := qq474 + qq455
                                                           have qq476 := HeckeWeil.Money.payScale 17724 10000 (qq475 + qq472) (qq461 + qq472) qq14 qq473
                                                           have qq477 := HeckeWeil.Money.payRight _ _ _ qq469 _ (HeckeWeil.Money.payLeaf 17724 17724 qq20)
                                                           let qq478 := qq469 + HeckeWeil.Money.scale 35448 qq20
                                                           have qq479 := HeckeWeil.Money.payRight 17724 qq470 qq478 qq465 qq20 qq477
                                                           have qq480 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq451 _ qq479)
                                                           have qq483 := HeckeWeil.Money.payRight _ _ _ (qq465 + qq478) _ (@HeckeWeil.Money.payLeft 17724 qq71 _ qq450 qq23 (@HeckeWeil.Money.payLeaf 0 17724 qq23))
                                                           let qq485 := qq71 + qq450
                                                           let qq486 := qq471 + qq485
                                                           have qq487 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (@HeckeWeil.Money.payRight 14179200000 _ qq455 qq474 qq16 (@HeckeWeil.Money.payLeft 14179200000 qq80 qq452 qq454 qq16
                                                             (@HeckeWeil.Money.payLeaf 0 14179200000 qq16)))
                                                           let qq488 := qq474 + (qq80 + qq454)
                                                           have qq489 := HeckeWeil.Money.payScale 141792000 100 (qq488 + qq486) (qq475 + qq486) qq16 qq487
                                                           have qq490 := HeckeWeil.Money.payRight _ _ _ qq471 _ (@HeckeWeil.Money.payRight 141792000 qq450 _ qq71 qq25 (@HeckeWeil.Money.payLeft 141792000 _ _ qq449 qq25
                                                             (@HeckeWeil.Money.payLeaf 141792000 141792000 qq25)))
                                                           have qq492 := HeckeWeil.Money.payRight _ _ _ qq474 _ (@HeckeWeil.Money.payRight 14179200000 _ qq454 qq80 qq11 (@HeckeWeil.Money.payRight 14179200000 qq116 qq453 _ qq11
                                                             (@HeckeWeil.Money.payLeaf 0 14179200000 qq11)))
                                                           let qq493 := HeckeWeil.Money.scale 283584000 qq25
                                                           let qq494 := qq471 + (qq71 + (qq493 + qq449))
                                                           have qq495 := HeckeWeil.Money.payRight _ _ _ qq471 _ (@HeckeWeil.Money.payRight 14179200000 _ _ qq71 qq31 (@HeckeWeil.Money.payRight 14179200000 qq449 _ qq493 qq31
                                                             (@HeckeWeil.Money.payLeaf 14179200000 14179200000 qq31)))
                                                           let qq496 := qq80 + (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq116)
                                                           let qq497 := qq474 + qq496
                                                           let qq500 := qq471 + (qq71 + (qq493 + HeckeWeil.Money.scale 28358400000 qq31))
                                                           have qq501 := HeckeWeil.Money.payLeft _ _ _ qq500 _ (@HeckeWeil.Money.payLeft 6931 _ qq474 qq496 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                                           let qq502 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 35448000 qq14
                                                           let qq503 := qq502 + qq496 + qq500
                                                           have qq504 := HeckeWeil.Money.payScale 1 6931 qq503 (qq497 + qq500) 1 qq501
                                                           have qq505 := HeckeWeil.Money.payLeaf 27724 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq506 := HeckeWeil.Money.payRight _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq116 _ qq505)
                                                           have qq507 := HeckeWeil.Money.payLeft _ _ _ qq500 _ (HeckeWeil.Money.payRight _ _ _ qq502 _ qq506)
                                                           let qq508 := HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq116
                                                           let qq509 := qq80 + qq508
                                                           have qq510 := HeckeWeil.Money.payScale 1 10000 qq503 (qq502 + qq509 + qq500) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq507
                                                           have qq512 := HeckeWeil.Money.payLeft _ _ _ qq508 _ (HeckeWeil.Money.payLeaf 0 14179200000 qq16)
                                                           let qq513 := qq452 + qq508
                                                           have qq514 := HeckeWeil.Money.payRight 14179200000 qq509 qq513 qq502 qq16 qq512
                                                           have qq516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 35448000 141792000 qq14)
                                                           have qq517 := HeckeWeil.Money.payLeft _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq513 _ qq516)
                                                           have qq520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 14179200000 qq11)
                                                           let qq521 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 177240000 qq14
                                                           have qq522 := HeckeWeil.Money.payRight _ _ _ qq521 _ (HeckeWeil.Money.payRight _ _ _ qq452 _ qq520)
                                                           have qq524 := HeckeWeil.Money.payLeaf 37724 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           have qq525 := HeckeWeil.Money.payRight _ _ _ qq452 _ (HeckeWeil.Money.payLeft _ _ _ qq453 _ qq524)
                                                           let qq526 := qq465 + qq447
                                                           let qq527 := qq526 + qq485
                                                           have qq528 := HeckeWeil.Money.payLeft _ _ _ qq527 _ (HeckeWeil.Money.payRight _ _ _ qq521 _ qq525)
                                                           let qq529 := qq521 + (qq452 + (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq453))
                                                           let qq530 := qq521 + (qq452 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq453))
                                                           have qq531 := HeckeWeil.Money.payScale 17724 1 (qq529 + qq527) (qq530 + qq527) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq528
                                                           have qq532 := HeckeWeil.Money.payRight _ _ _ qq526 _ (@HeckeWeil.Money.payLeft 17724 qq71 _ qq450 qq23 (@HeckeWeil.Money.payLeaf 0 17724 qq23))
                                                           have qq533 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq531 (HeckeWeil.Money.payRight _ _ _ qq530 _ qq532)
                                                           have qq535 := HeckeWeil.Money.payRight _ _ _ qq521 _ (@HeckeWeil.Money.payRight 27724 qq454 _ qq452 _ (@HeckeWeil.Money.payLeft 27724 _ _ qq453 _
                                                             (@HeckeWeil.Money.payLeaf 27724 27724 _)))
                                                           let qq536 := qq526 + qq451
                                                           have qq537 := HeckeWeil.Money.payScale 6931 4 (qq521 + qq455 + qq536) (qq530 + qq536) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq536 _ qq535)
                                                           have qq538 := HeckeWeil.Money.payLeft _ _ _ qq536 _ (@HeckeWeil.Money.payLeft 6931 qq521 _ qq455 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                                           have qq543 := fun (qq434 : qq4 = HeckeWeil.Money.scale 2000 qq14) (qq435 : qq7 = -qq4) (qq436 : qq20 = HeckeWeil.Money.scale 10000 qq14) (qq437 : qq23 = -qq20)
                                                             (qq438 : qq25 = qq304) (qq439 : qq31 = qq11) (qq440 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq441 : qq31 ≤ qq16)
                                                             (qq442 : qq25 ≤ qq14) (qq443 : 0 < qq11) (qq444 : qq7 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq23) =>
                                                             have qq463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq457 qq462 (HeckeWeil.Money.weakenEq _ _ qq434) :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payNeg 17724 _ _ qq4 (@HeckeWeil.Money.payRight 17724 qq459 _ qq461 qq4 (HeckeWeil.Money.payLeft _ _ _ qq451 _ qq448)))
                                                             (HeckeWeil.Money.payRight _ _ _ qq461 _ qq466) (HeckeWeil.Money.flipEq _ _ qq435) :); have qq481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq476 qq480
                                                             (HeckeWeil.Money.flipEq _ _ qq436) :); have qq482 := (HeckeWeil.Money.stepLL _ _ _ qq463 (HeckeWeil.Money.stepLL _ _ _ qq467 qq481) :);
                                                             have qq484 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq475 _ qq483) (@HeckeWeil.Money.payNeg 17724 _ _ qq20
                                                             (@HeckeWeil.Money.payRight 17724 _ _ qq475 qq20 (@HeckeWeil.Money.payLeft 17724 qq471 _ _ qq20 qq479))) (HeckeWeil.Money.weakenEq _ _ qq437) :);
                                                             have qq491 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq489 (HeckeWeil.Money.payRight _ _ _ qq488 _ qq490) (HeckeWeil.Money.flipEq _ _ qq438) :);
                                                             have qq498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq494 _ qq492) (HeckeWeil.Money.payRight _ _ _ qq497 _ qq495)
                                                             (HeckeWeil.Money.flipEq _ _ qq439) :); have qq499 := (HeckeWeil.Money.stepLL _ _ _ qq484 (HeckeWeil.Money.stepLL _ _ _ qq491 qq498) :);
                                                             have qq511 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq504 qq510 qq440 :); have qq515 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 14179200000 qq494 qq500 _ qq31 qq495) (HeckeWeil.Money.payLeft _ _ _ qq494 _ qq514) qq441 :); have qq518 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                             (@HeckeWeil.Money.payRight 141792000 qq486 qq494 _ qq25 qq490) qq517 qq442 :); have qq519 := (HeckeWeil.Money.stepTL _ _ _ qq511 (HeckeWeil.Money.stepLL _ _ _ qq515 qq518) :);
                                                             have qq523 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 14179200000 _) (HeckeWeil.Money.payLeft _ _ _ qq486 _ qq522) qq443 :);
                                                             have qq534 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ qq486 _ qq7 (@HeckeWeil.Money.payLeft 17724 _ qq471 qq485 qq7
                                                             (HeckeWeil.Money.payRight _ _ _ qq465 _ qq464))) qq533 qq444 :); have qq542 := (fun (qq445 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                             have qq539 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq537 qq538 qq445 :); have qq540 := (HeckeWeil.Money.stepTT _ _ _ qq523 (HeckeWeil.Money.stepTT _ _ _ qq534 qq539) :);
                                                             have qq541 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq482 qq499) (HeckeWeil.Money.stepTT _ _ _ qq519 qq540) :); (HeckeWeil.Money.crash _ qq541 :) :);
                                                             (HeckeWeil.Money.refuteLt _ _ qq542 :)
                                                           have qq550 := fun (qq1 : (¬1 / qq2 + 1 / qq2 ≤ 1 / ParamV.P u ^ 2000 :)) => have qq266 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq265 qq1) :);
                                                             have qq267 := (HeckeWeil.Money.protectCut _ qq249 (HeckeWeil.Money.NormLemma.rr qq224) qq266 :); have qq268 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                                                             (HeckeWeil.Money.Bridge.right qq6) _ qq227 _ qq220 qq222 qq267 :); have qq269 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq194 _ qq210)
                                                             (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq217 qq219) qq268 :); have qq544 := (HeckeWeil.Money.protectCut _ qq543 (HeckeWeil.Money.DB.powLog (ParamV.P u) 2000) (log_inv qq3)
                                                             (HeckeWeil.Money.DB.powLog (ParamV.P u) 10000) (log_inv (ParamV.P u ^ 10000 :)) (HeckeWeil.Money.DB.powLog qq15 100)
                                                             (HeckeWeil.Money.DB.rpLog _ _ _ qq118 qq119) HeckeWeil.Money.LogConst.lower qq189 qq199 qq152 qq268 :); have qq545 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                             (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                             (HeckeWeil.Money.Bridge.dyadic _ _ _ qq433 2) HeckeWeil.Money.DB.onePos qq544 :); have qq546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq424
                                                             (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq430 qq432) qq545 :); have qq547 := (HeckeWeil.Money.stepTL _ _ _ qq370 (HeckeWeil.Money.stepLL _ _ _ qq423 qq546) :);
                                                             have qq548 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq269 qq287) qq547 :); have qq549 := (HeckeWeil.Money.stepLT _ _ _
                                                             (HeckeWeil.Money.stepLL _ _ _ qq88 qq156) (HeckeWeil.Money.stepTT _ _ _ qq207 qq548) :); (HeckeWeil.Money.crash _ qq549 :)
                                                           exact Classical.byContradiction qq550)
  linarith

lemma digit (e) : T.digitV q p e = u.h * (
    pair (E T p q e) (s.meter.f u.base p.full) - pair (E T p q e) (s.meter.f u.base p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.base.ratio x) (dil u.base.ratio y) = pair x y := by
    rw [pair_dil_left u.base.ratio_pos.le, pair_dil_right u.base.ratio_pos.le,
      ← mul_assoc u.base.ratio, ← sq, u.base.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u.base p.full = cadd (s.meter.f u.base p.m) (s.meter.f u.base p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u.base p.full) = pair (E T p q 0) (s.meter.f u.base p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u.base p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u.base p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digitV q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u.base p.full) (s.meter.f u.base p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u.base p.full) (s.meter.f u.base p.m)
  have d : dist (s.meter.f u.base p.full) (s.meter.f u.base p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

set_option maxHeartbeats 4000000 in
lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digitV q p (dir i - dir j)| ≤ 1/u.P^4 := by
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
   let qq2 := ParamV.P u ^ 10000
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 := ParamV.h u * (1 / qq2 + 2 / ParamV.P u ^ 6 + 1 / qq2)
   let qq5 := ParamV.P u ^ 4
   let qq6 := log qq5⁻¹
   let qq7 := ParamV.P u ^ 6
   let qq8 := log qq7
   let qq9 := HeckeWeil.Money.scale 1733 qq8
   let qq10 := HeckeWeil.Money.scale 1733 qq6 + qq9
   have qq11 := HeckeWeil.Money.payLeft _ _ _ qq10 _ (HeckeWeil.Money.payLeaf 0 1733 (log qq5))
   have qq12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ qq11
   let qq13 : ℝ := Nat.cast (Param.r u.base)
   let qq14 := log qq13
   let qq15 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + HeckeWeil.Money.scale 346600 qq14
   let qq16 := log (ParamV.P u)
   let qq17 := HeckeWeil.Money.scale 10398 qq16 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq18 := qq15 + qq17
   let qq19 := log qq7⁻¹
   let qq20 := HeckeWeil.Money.scale 1733 qq19
   let qq21 := HeckeWeil.Money.NormLemma.qp 1 0 * qq7⁻¹
   let qq22 := log qq21
   let qq23 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq22
   let qq24 := qq20 + qq23
   let qq25 := log qq14
   let qq26 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq25
   let qq27 := ParamV.P u ^ 10000
   let qq28 := qq27⁻¹
   let qq29 := qq28 + qq21
   let qq30 := qq29 + qq28
   let qq31 := qq30 * qq14
   let qq32 := log qq31
   let qq33 := log qq30
   let qq34 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq33
   let qq35 := qq26 + (HeckeWeil.Money.scale 1733 qq32 + qq34)
   let qq36 : ℝ := Nat.cast u.base.t
   let qq37 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq36
   let qq38 := log qq37
   let qq39 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 qq38
   let qq40 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq39
   let qq41 := log qq36
   let qq42 := HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 qq41
   let qq43 := log (qq13 ^ 100)
   let qq44 := qq42 + (HeckeWeil.Money.scale 3466 qq43 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq45 := qq40 + qq44
   let qq46 := qq24 + qq35 + qq45
   have qq47 := HeckeWeil.Money.payLeft _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq18 _ qq12)
   let qq48 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + (HeckeWeil.Money.scale 0 (log qq5) + qq10)
   have qq49 := HeckeWeil.Money.payLeft _ _ _ qq48 _ (@HeckeWeil.Money.payRight 6932 qq17 _ qq15 qq16 (@HeckeWeil.Money.payLeft 6932 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 10398 6932 qq16)))
   let qq50 := qq15 + (HeckeWeil.Money.scale 17330 qq16 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq51 := HeckeWeil.Money.payScale 1733 4 (qq18 + qq48 + qq46) (qq50 + qq48 + qq46) qq16 (HeckeWeil.Money.payLeft _ _ _ qq46 _ qq49)
   have qq52 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 4)
   have qq53 := HeckeWeil.Money.payLeft _ _ _ qq9 _ (HeckeWeil.Money.payLeaf 1733 1733 qq6)
   let qq54 := HeckeWeil.Money.scale 1733 (log qq5)
   have qq55 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq53)
   have qq56 := HeckeWeil.Money.payLeft _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq50 _ qq55)
   have qq57 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1733 _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ qq46 _ (@HeckeWeil.Money.payRight 1733 qq48 _ qq50 _ qq12))) qq56 (HeckeWeil.Money.flipEq _ _ (log_inv qq5))
   have qq58 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq47 qq51 qq52) qq57
   have qq59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 6932 10398 qq16)
   let qq60 := HeckeWeil.Money.scale 3466 qq6
   let qq61 := qq54 + (qq60 + qq9)
   let qq62 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + qq61
   have qq63 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (HeckeWeil.Money.payRight _ _ _ qq15 _ qq59)
   let qq64 := HeckeWeil.Money.scale 6932 qq16 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq65 := qq15 + qq64
   let qq66 := qq65 + qq62
   have qq67 := HeckeWeil.Money.payScale 1733 6 (qq66 + qq46) (qq50 + qq62 + qq46) qq16 (HeckeWeil.Money.payLeft _ _ _ qq46 _ qq63)
   have qq68 := HeckeWeil.Money.payRight _ _ _ qq60 _ (HeckeWeil.Money.payLeaf 1733 1733 qq8)
   have qq69 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq68)
   have qq70 := HeckeWeil.Money.payLeft _ _ _ qq46 _ (HeckeWeil.Money.payRight _ _ _ qq65 _ qq69)
   have qq71 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 6)
   have qq72 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (@HeckeWeil.Money.payLeft 1733 _ qq24 qq35 qq19 (@HeckeWeil.Money.payLeft 1733 _ qq20 qq23 qq19 (@HeckeWeil.Money.payLeaf 0 1733 qq19)))
   have qq73 := HeckeWeil.Money.payRight _ _ _ (qq65 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + (qq54 + (qq60 + HeckeWeil.Money.scale 3466 qq8)))) _ qq72
   have qq74 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq73 (@HeckeWeil.Money.payNeg 1733 _ _ qq8 (@HeckeWeil.Money.payLeft 1733 qq66 _ _ qq8 (HeckeWeil.Money.payRight _ _ _ qq65 _ qq69))) (HeckeWeil.Money.weakenEq _ _ (log_inv qq7))
   have qq75 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (@HeckeWeil.Money.payLeft 346600 _ qq15 qq64 qq14 (@HeckeWeil.Money.payRight 346600 _ _ _ qq14 (@HeckeWeil.Money.payLeaf 0 346600 qq14)))
   let qq76 := HeckeWeil.Money.scale 0 qq19
   let qq77 := qq76 + qq23
   let qq78 := qq77 + qq35
   let qq79 := qq78 + qq45
   let qq80 := HeckeWeil.Money.scale 0 qq14
   let qq81 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq80
   let qq82 := qq81 + qq64 + qq62
   have qq83 := HeckeWeil.Money.payScale 3466 100 (qq82 + qq79) (qq66 + qq79) qq14 (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq75)
   have qq84 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 3466 3466 qq43)
   have qq85 := HeckeWeil.Money.payRight _ _ _ qq40 _ (HeckeWeil.Money.payRight _ _ _ qq42 _ qq84)
   have qq86 := HeckeWeil.Money.payRight _ _ _ qq82 _ (HeckeWeil.Money.payRight _ _ _ qq78 _ qq85)
   have qq87 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq13 100)
   have qq88 := HeckeWeil.Money.stepLL _ _ _ qq74 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq83 qq86 qq87)
   have qq89 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq67 qq70 qq71) qq88
   have qq90 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq81 qq64 _
     (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq80 _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let qq91 := HeckeWeil.Money.scale 6932 qq43
   let qq92 := qq91 + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq93 := qq78 + (qq40 + (qq42 + qq92))
   let qq94 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 1 + qq80
   let qq95 := qq94 + qq64
   let qq96 := qq95 + qq62
   let qq97 := qq96 + qq93
   have qq98 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq97 (qq82 + qq93) 1
     (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq90)
   have qq99 := HeckeWeil.Money.payLeft _ _ _ qq62 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq64 _ qq94 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ _ _ _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 _)))
   have qq100 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 1 qq97 (qq94 + (HeckeWeil.Money.scale 6932 qq16 + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq62 + qq93)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq99)
   have qq101 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq98 qq100 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq102 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq103 := HeckeWeil.Money.payRight _ _ _ qq42 _ (HeckeWeil.Money.payRight _ _ _ qq91 _ qq102)
   have qq104 := HeckeWeil.Money.payRight _ _ _ qq78 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq103)
   have qq105 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq99) (HeckeWeil.Money.payRight _ _ _ qq96 _ qq104) (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have qq106 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 (log 1)
   have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq106
   have qq108 := HeckeWeil.Money.payRight _ _ _ qq95 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq107)
   let qq109 := qq91 + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq110 := qq40 + (qq42 + qq109)
   have qq111 := HeckeWeil.Money.payLeft _ _ _ (qq78 + qq110) _ qq108
   have qq112 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 117941868374797271436405638935850862090647867 _) qq111 (HeckeWeil.Money.flipEq _ _ log_one)
   have qq113 := HeckeWeil.Money.payRight _ _ _ qq77 _ (@HeckeWeil.Money.payRight 1733 _ _ qq26 qq32 (@HeckeWeil.Money.payLeft 1733 _ _ qq34 qq32 (@HeckeWeil.Money.payLeaf 0 1733 qq32)))
   let qq114 := qq95 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + qq61)
   have qq115 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq113)
   have qq116 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1733 qq33
   let qq117 := HeckeWeil.Money.scale 0 qq32
   have qq118 := HeckeWeil.Money.payRight _ _ _ qq26 _ (HeckeWeil.Money.payRight _ _ _ qq117 _ qq116)
   have qq119 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (HeckeWeil.Money.payRight _ _ _ qq77 _ qq118)
   have qq120 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1733 qq25
   let qq121 := qq117 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943555466 qq33
   have qq122 := HeckeWeil.Money.payRight _ _ _ qq77 _ (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq120)
   have qq123 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq122)
   have qq124 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq119) qq123
   have qq125 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq5) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 2)
   have qq126 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) 10000
   have qq127 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 9999)
   have qq128 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 9999
   have qq129 := HeckeWeil.Money.NormLemma.tr _ _ _ qq126 (HeckeWeil.Money.NormLemma.tr _ _ _ qq127 qq128)
   have qq130 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq129)
   have qq131 := HeckeWeil.Money.NormLemma.tr _ _ _ qq130 (HeckeWeil.Money.NormLemma.ti1' qq28)
   have qq132 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 qq2) qq131
   have qq133 := HeckeWeil.Money.Translate.rdiv 2 (ParamV.P u ^ 6 :)
   have qq134 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have qq135 := HeckeWeil.Money.NormLemma.tr _ _ _ qq134 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 5)
   have qq136 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 6) qq135
   have qq137 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq136)
   have qq138 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq132 (HeckeWeil.Money.NormLemma.tr _ _ _ qq133 qq137)
   have qq139 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq138 qq132
   have qq140 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq14) qq139
   have qq141 := HeckeWeil.Money.NormLemma.tr _ _ _ qq140 (HeckeWeil.Money.NormLemma.ticomm qq14 qq30)
   have qq142 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 4 :)
   have qq143 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 3)
   have qq144 := HeckeWeil.Money.NormLemma.tr _ _ _ qq143 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 3)
   have qq145 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 4) qq144
   have qq146 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq145)
   have qq147 := HeckeWeil.Money.NormLemma.tr _ _ _ qq146 (HeckeWeil.Money.NormLemma.ti1' (qq5⁻¹))
   have qq148 := HeckeWeil.Money.Translate.r_le qq4 _ _ _ qq141 (HeckeWeil.Money.NormLemma.tr _ _ _ qq142 qq147)
   have qq152 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1733 qq22
   let qq153 := HeckeWeil.Money.scale 117941868374797271436405638935850862090651333 qq25
   let qq154 := qq153 + qq121
   have qq155 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq76 _ qq152)
   have qq156 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payLeft _ _ _ qq110 _ qq155)
   have qq157 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1)) _ qq157
   have qq159 := HeckeWeil.Money.payRight _ _ _ qq95 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq158)
   let qq160 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq22
   have qq161 := HeckeWeil.Money.payLeft _ _ _ (qq76 + qq160 + qq154 + qq110) _ qq159
   have qq162 := HeckeWeil.Money.payLeft _ _ _ qq110 _ (@HeckeWeil.Money.payLeft 1733 _ _ qq154 qq19 (@HeckeWeil.Money.payLeft 1733 qq76 qq20 qq160 qq19 (@HeckeWeil.Money.payLeaf 0 1733 qq19)))
   let qq163 := qq95 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728001733 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + qq61)
   have qq164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq161 (HeckeWeil.Money.payRight _ _ _ qq163 _ qq162)
   have qq165 := HeckeWeil.Money.DB.rpPos _ qq36 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq166 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq36 qq36
     (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq36)))
   have qq167 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq13) qq166
   have qq168 := HeckeWeil.Money.Translate.yes _ _ qq167 (Param.r_eq u.base)
   have qq169 := HeckeWeil.Money.stepTL _ _ _ qq165 (HeckeWeil.Money.flipEq _ _ qq168)
   have qq170 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ qq13 qq13 _ _ (HeckeWeil.Money.NormLemma.rr qq13) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq13 99))
   have qq171 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq170 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have qq172 := HeckeWeil.Money.Translate.yes _ _ qq171 (@And.left _ _ (@ParamV.P_bounds u))
   have qq173 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq169) qq172
   have qq174 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq7) (HeckeWeil.Money.DB.evenPos _ 6 qq173)
   have qq175 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 (qq7⁻¹)) qq174
   have qq176 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq175)
   have qq177 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq156 qq164 qq176
   have qq181 := HeckeWeil.Money.payLeaf 0 117941868374797271436405638935850862090647867 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq182 := HeckeWeil.Money.scale 0 qq41
   let qq183 := qq182 + qq109
   have qq184 := HeckeWeil.Money.payLeft _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq181)
   let qq185 := qq20 + qq160 + qq154
   have qq186 := HeckeWeil.Money.payRight _ _ _ qq163 _ (HeckeWeil.Money.payRight _ _ _ qq185 _ qq184)
   have qq187 := HeckeWeil.Money.payRight _ _ _ qq185 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq183 _ qq40 qq41 (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 qq182 qq42 qq109 qq41
     (@HeckeWeil.Money.payLeaf 0 117941868374797271436405638935850862090647867 qq41)))
   have qq188 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq186 (HeckeWeil.Money.payRight _ _ _ qq163 _ qq187)
   have qq189 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090647867 117941868374797271436405638935850862090647867 qq38
   have qq190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq189
   have qq191 := HeckeWeil.Money.payRight _ _ _ qq185 _ (HeckeWeil.Money.payLeft _ _ _ qq183 _ qq190)
   let qq193 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq36)
   have qq197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq37) _ (HeckeWeil.Money.payLeaf 0 1 qq193)
   let qq198 := HeckeWeil.Money.scale 1 qq14
   have qq199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq193) _ (HeckeWeil.Money.payLeaf 1 1 qq37)
   have qq205 := fun (qq192 : qq193 = qq37) (qq194 : 0 < qq14) (qq195 : qq14 ≤ qq193) => have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq198 _ qq197) (HeckeWeil.Money.payRight _ _ _ qq198 _ qq199)
     (HeckeWeil.Money.weakenEq _ _ qq192) :); have qq201 := (HeckeWeil.Money.stepLT _ _ _ qq200 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq14 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 qq198 _ _ qq14
     (@HeckeWeil.Money.payLeaf 1 1 qq14)) qq194) :); have qq204 := (fun (qq196 : qq37 ≤ 0) => have qq202 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq37 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq37 qq199)
     (@HeckeWeil.Money.payZero 1 _) qq196) (@HeckeWeil.Money.payLe 1 _ _ _ qq14 qq193 (@HeckeWeil.Money.payLeft 1 qq198 _ _ qq14 (@HeckeWeil.Money.payLeaf 1 1 qq14)) (HeckeWeil.Money.payRight _ _ _ qq198 _ qq197) qq195) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq201 qq202) :) :); (HeckeWeil.Money.refuteLe _ _ qq204 :)
   have qq206 := HeckeWeil.Money.NormLemma.ticomm qq36 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq207 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq213 := fun (qq208 : 0 < qq31) (qq209 : 0 ≤ qq30) => have qq212 := (fun (qq210 : qq14 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ qq209 qq210) qq208 :); (HeckeWeil.Money.refuteLe _ _ qq212 :)
   have qq214 := @Site.X._proof_1 qqi1 V qqi2 w K s
   have qq215 := @dist_nonneg (Site.X s) ((instFlagsF s.L).toWBTCone.toPseudoMetricSpace) (E T p q (dir i - dir j)) (E T p q 0)
   have qq216 := HeckeWeil.Money.stepLL _ _ _ qq215 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ qq30 (@HeckeWeil.Money.NormLemma.rr _) qq139) b)
   have qq218 := HeckeWeil.Money.DB.logPosLe _ _ qq169 (HeckeWeil.Money.weakenEq _ _ qq168)
   have qq222 := HeckeWeil.Money.payLeaf 1733 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1)) _ qq222
   have qq224 := HeckeWeil.Money.payRight _ _ _ qq95 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq223)
   let qq225 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 qq38
   let qq226 := qq185 + (qq225 + qq183)
   let qq227 := HeckeWeil.Money.scale 1733 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + qq61
   let qq228 := qq95 + qq227 + qq226
   have qq229 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727997500000000000000000000000000000000000000000000000000000000017014118346046923173168730371588410572800 10000 qq228 (qq163 + qq226) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq226 _ qq224)
   have qq230 := HeckeWeil.Money.payLeft _ _ _ qq227 _ (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 qq94 _ qq64 _
     (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 _ _ qq80 _
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 _)))
   let qq231 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000235883736749594542872811277871701724181299200 1 + qq80
   let qq232 := qq231 + qq64 + qq227
   have qq233 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727997500000000000000000000000000000000000000000000000000000000017014118346046923173168730371588410572800 6932 qq228 (qq232 + qq226) 1
     (HeckeWeil.Money.payLeft _ _ _ qq226 _ qq230)
   have qq234 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq229 qq233 HeckeWeil.Money.LogConst.upper
   have qq235 := HeckeWeil.Money.payRight _ _ _ qq182 _ (HeckeWeil.Money.payRight _ _ _ qq91 _ qq102)
   have qq236 := HeckeWeil.Money.payRight _ _ _ qq185 _ (HeckeWeil.Money.payRight _ _ _ qq225 _ qq235)
   have qq237 := HeckeWeil.Money.payLeaf 0 117941868374797271436405638935850862090647867 qq41
   have qq238 := HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 (qq182 + qq92) (qq42 + qq92) qq225 qq41 (HeckeWeil.Money.payLeft _ _ _ qq92 _ qq237)
   have qq239 := HeckeWeil.Money.payRight _ _ _ qq232 _ (HeckeWeil.Money.payRight _ _ _ qq185 _ qq238)
   have qq240 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq241 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq242 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq241
   have qq243 := HeckeWeil.Money.NormLemma.tr _ _ _ qq242 (@HeckeWeil.Money.NormLemma.ti1' _)
   have qq244 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq243
   have qq245 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq244) (HeckeWeil.Money.NormLemma.rr qq36)
   have qq246 := HeckeWeil.Money.Translate.yes _ _ qq245 (Param.t_big u.base)
   have qq247 := HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) qq246
   have qq248 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq232 _ qq236) qq239 qq247
   have qq249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 6932 3466 qq16)
   have qq250 := HeckeWeil.Money.payLeft _ _ _ qq227 _ (HeckeWeil.Money.payRight _ _ _ qq231 _ qq249)
   let qq251 := qq225 + qq44
   have qq252 := HeckeWeil.Money.payLeft _ _ _ (qq185 + qq251) _ qq250
   have qq253 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq169) qq172
   have qq254 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3466 _ _ qq232 qq43 (@HeckeWeil.Money.payRight 3466 _ _ qq185 qq43 (@HeckeWeil.Money.payRight 3466 qq44 _ qq225 qq43
     (HeckeWeil.Money.payRight _ _ _ qq42 _ qq84)))) qq252 qq253
   have qq255 := HeckeWeil.Money.payLeft _ _ _ qq251 _
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ _ qq154 qq22
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ qq160 qq20 qq22
     (@HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq22)))
   let qq256 := qq231 + qq17
   let qq257 := qq256 + qq227
   let qq258 := HeckeWeil.Money.scale 0 qq22
   let qq259 := qq20 + qq258
   have qq260 := HeckeWeil.Money.payRight _ _ _ qq259 _
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq121 _ qq153 qq33
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ _ qq117 qq33
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943555466 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 qq33)))
   have qq261 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq260)
   let qq266 := HeckeWeil.Money.scale 0 qq21
   have qq267 := HeckeWeil.Money.payLeft _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 1 1 qq28)
   let qq268 := HeckeWeil.Money.scale 1 qq29
   let qq269 := HeckeWeil.Money.scale 1 qq30
   let qq270 := qq268 + qq269
   have qq271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 qq28) _ (HeckeWeil.Money.payLeaf 0 1 qq21)
   have qq272 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq267) (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq271)
   have qq274 := HeckeWeil.Money.payLeft _ _ _ qq269 _ (HeckeWeil.Money.payLeaf 1 1 qq29)
   let qq275 := HeckeWeil.Money.scale 0 qq28 + qq266
   have qq276 := HeckeWeil.Money.payLeft _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 0 1 qq28)
   let qq277 := HeckeWeil.Money.scale 2 qq29
   let qq278 := qq277 + qq269
   have qq279 := HeckeWeil.Money.payLeft 1 qq275 (HeckeWeil.Money.scale 1 qq28 + qq266) qq278 qq28 qq276
   have qq280 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq275 _ qq274) qq279
   let qq282 := HeckeWeil.Money.scale 2 qq30
   let qq283 := qq268 + qq282
   have qq284 := HeckeWeil.Money.payLeft _ _ _ qq266 _ (HeckeWeil.Money.payLeaf 0 2 qq28)
   have qq285 := HeckeWeil.Money.payLeft 2 qq275 (HeckeWeil.Money.scale 2 qq28 + qq266) qq283 qq28 qq284
   have qq290 := fun (qq262 : qq29 = qq29) (qq263 : qq30 = qq30) (qq264 : 0 < qq28) => have qq273 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq272 (@HeckeWeil.Money.payRight 1 qq270 _ _ qq29 (@HeckeWeil.Money.payLeft 1 qq268 _ qq269 qq29
     (@HeckeWeil.Money.payLeaf 1 1 qq29))) (HeckeWeil.Money.flipEq _ _ qq262) :); have qq281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq280 (@HeckeWeil.Money.payRight 1 qq270 _ qq275 qq30 (@HeckeWeil.Money.payRight 1 qq269 _ qq268 qq30
     (@HeckeWeil.Money.payLeaf 1 1 qq30))) (HeckeWeil.Money.flipEq _ _ qq263) :); have qq286 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 2 (qq275 + qq283)) qq285 qq264 :); have qq289 := (fun (qq265 : qq30 ≤ qq21) =>
     have qq287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 qq270 qq283 _ qq30 (@HeckeWeil.Money.payRight 1 qq269 qq282 qq268 qq30 (@HeckeWeil.Money.payLeaf 1 1 qq30)))
     (HeckeWeil.Money.payLeft _ _ _ qq270 _ qq271) qq265 :); have qq288 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq273 qq281) (HeckeWeil.Money.stepTL _ _ _ qq286 qq287) :); (HeckeWeil.Money.crash _ qq288 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq289 :)
   have qq291 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq27) (HeckeWeil.Money.DB.evenPos _ 10000 qq173)
   have qq292 := HeckeWeil.Money.protectCut _ qq290 (HeckeWeil.Money.NormLemma.rr qq29) (HeckeWeil.Money.NormLemma.rr qq30) qq291
   have qq293 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq21) _ _ _ (HeckeWeil.Money.Bridge.right qq30) qq175 qq292
   have qq294 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq257 _ qq255) qq261 qq293
   have qq295 := HeckeWeil.Money.stepLT _ _ _ qq248 (HeckeWeil.Money.stepLT _ _ _ qq254 qq294)
   have qq297 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090651333 117941868374797271436405638935850862090647867 qq25
   let qq298 := qq117 + HeckeWeil.Money.scale 3402823669209384634633746074317682114559949999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887107466 qq33
   have qq299 := HeckeWeil.Money.payRight _ _ _ qq259 _ (HeckeWeil.Money.payLeft _ _ _ qq298 _ qq297)
   let qq300 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq39 + qq44
   have qq301 := HeckeWeil.Money.payRight _ _ _ qq257 _ (HeckeWeil.Money.payLeft _ _ _ qq300 _ qq299)
   have qq305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq193) _ (HeckeWeil.Money.payLeaf 0 1 qq37)
   have qq306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq37) _ (HeckeWeil.Money.payLeaf 1 1 qq193)
   have qq311 := fun (qq302 : qq193 = qq37) (qq303 : qq193 ≤ qq14) => have qq307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq198 _ qq305) (HeckeWeil.Money.payRight _ _ _ qq198 _ qq306)
     (HeckeWeil.Money.flipEq _ _ qq302) :); have qq310 := (fun (qq304 : qq14 < qq37) => have qq308 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq193 qq14 (HeckeWeil.Money.payRight _ _ _ qq198 _ qq306)
     (@HeckeWeil.Money.payLeft 1 qq198 _ _ qq14 (@HeckeWeil.Money.payLeaf 1 1 qq14)) qq303) (@HeckeWeil.Money.payLt 0 _ _ _ qq14 qq37 (@HeckeWeil.Money.payLeft 1 qq198 _ _ qq14 (@HeckeWeil.Money.payLeaf 1 1 qq14))
     (HeckeWeil.Money.payRight _ _ _ qq198 _ qq305) qq304) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq307 qq308) :) :); (HeckeWeil.Money.refuteLt _ _ qq310 :)
   have qq312 := HeckeWeil.Money.DB.logPosLe _ _ qq165 (HeckeWeil.Money.flipEq _ _ qq168)
   have qq313 := HeckeWeil.Money.protectCut _ qq311 (HeckeWeil.Money.DB.rpLog _ _ _ qq206 qq207) qq312
   have qq316 := HeckeWeil.Money.payLeft _ _ _ qq300 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090649600 _ _ qq259 qq25 (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090649600 qq26 _ qq298 qq25
     (@HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 117941868374797271436405638935850862090649600 qq25)))
   let qq317 := HeckeWeil.Money.scale 15096559151974050743859921783788910347603150533 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + qq61
   let qq318 := qq81 + qq17 + qq317
   have qq319 := HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 117941868374797271436405638935850862090649600 1
   have qq320 := HeckeWeil.Money.payLeft _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq319)
   let qq321 := qq259 + (HeckeWeil.Money.scale 235883736749594542872811277871701724181299200 qq25 + qq298) + qq300
   have qq322 := HeckeWeil.Money.payLeft _ _ _ qq321 _ (HeckeWeil.Money.payLeft _ _ _ qq317 _ qq320)
   have qq323 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq318 _ qq316) qq322
   have qq324 := HeckeWeil.Money.payLeaf 1733 15096559151974050743859921783788910347603148800 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1)) _ qq324
   have qq326 := HeckeWeil.Money.payRight _ _ _ qq256 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq325)
   let qq327 := qq257 + qq321
   have qq328 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090649600 128 qq327 (qq256 + qq317 + qq321) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq321 _ qq326)
   have qq329 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq323 (HeckeWeil.Money.payNeg _ _ _ _ qq328)
   let qq330 := qq259 + (qq26 + qq298) + qq300
   let qq331 := qq25 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq332 := HeckeWeil.Money.payScale 346600 340282366920938463463374607431768211456 (qq318 + qq330) qq327 qq331 qq329
   have qq333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906478670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1) _
     (HeckeWeil.Money.payLeaf 0 346600 qq14)
   have qq334 := HeckeWeil.Money.payLeft _ _ _ qq317 _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq333)
   have qq336 := HeckeWeil.Money.payRight _ _ _ qq259 _
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 _ qq298 qq26 qq33
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq34 _ qq117 qq33
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq33)))
   let qq337 := qq18 + qq317
   have qq338 := HeckeWeil.Money.payRight _ _ _ qq337 _ (HeckeWeil.Money.payLeft _ _ _ qq300 _ qq336)
   have qq339 := HeckeWeil.Money.payLeaf 15096559151974050743859921783788910347603150533 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq340 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1)) _ qq339
   have qq341 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq340)
   let qq342 := qq26 + (qq117 + qq34)
   let qq343 := qq259 + qq342 + qq300
   let qq344 := qq18 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 235883736749594542872811277871701724181295734 (log 1) + qq61)
   have qq345 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 1 (qq337 + qq343) (qq344 + qq343) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq343 _ qq341)
   have qq346 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943553733 qq22
   have qq347 := HeckeWeil.Money.payLeft _ _ _ qq342 _ (HeckeWeil.Money.payRight _ _ _ qq20 _ qq346)
   have qq348 := HeckeWeil.Money.payRight _ _ _ qq344 _ (HeckeWeil.Money.payLeft _ _ _ qq300 _ qq347)
   have qq354 := fun (qq349 : 0 < qq31) (qq350 : 0 ≤ qq14) => have qq353 := (fun (qq351 : qq30 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq351 qq350) qq349 :); (HeckeWeil.Money.refuteLe _ _ qq353 :)
   let qq359 := HeckeWeil.Money.scale 4 qq28
   let qq361 := HeckeWeil.Money.scale 2 qq21
   have qq362 := HeckeWeil.Money.payLeft _ _ _ qq361 _ (HeckeWeil.Money.payLeaf 4 2 qq28)
   let qq363 := HeckeWeil.Money.scale 0 qq29 + qq282
   have qq364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq28) _ (HeckeWeil.Money.payLeaf 2 2 qq21)
   have qq365 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq363 _ qq362) (HeckeWeil.Money.payLeft _ _ _ qq363 _ qq364)
   let qq367 := HeckeWeil.Money.scale 0 qq30
   have qq368 := HeckeWeil.Money.payLeft _ _ _ qq367 _ (HeckeWeil.Money.payLeaf 0 2 qq29)
   let qq369 := HeckeWeil.Money.scale 4 qq21
   have qq370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq28 + qq369) _ qq368
   have qq371 := HeckeWeil.Money.payLeft _ _ _ qq369 _ (HeckeWeil.Money.payLeaf 6 2 qq28)
   let qq372 := qq277 + qq367
   have qq373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq370 (HeckeWeil.Money.payLeft _ _ _ qq372 _ qq371)
   let qq375 := qq359 + qq369
   have qq376 := HeckeWeil.Money.payScale 1 4 (qq375 + qq372) (HeckeWeil.Money.scale 8 qq28 + qq369 + qq372) qq28 (@HeckeWeil.Money.payLeft 4 _ _ qq372 qq28 (@HeckeWeil.Money.payLeft 4 qq359 _ qq369 qq28
     (@HeckeWeil.Money.payLeaf 4 4 qq28)))
   have qq377 := HeckeWeil.Money.payRight _ _ _ qq277 _ (HeckeWeil.Money.payLeaf 0 1 qq30)
   have qq382 := fun (qq356 : qq29 = qq29) (qq357 : qq30 = qq30) (qq358 : qq359 < qq30) => have qq366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq29 (@HeckeWeil.Money.payLeft 2 _ qq277 qq282 qq29
     (@HeckeWeil.Money.payLeaf 0 2 qq29))) qq365 (HeckeWeil.Money.weakenEq _ _ qq356) :); have qq374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ qq363 _ qq30 (@HeckeWeil.Money.payRight 2 _ qq282 _ qq30
     (@HeckeWeil.Money.payLeaf 0 2 qq30))) qq373 (HeckeWeil.Money.weakenEq _ _ qq357) :); have qq378 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq376 (HeckeWeil.Money.payRight _ _ _ qq375 _ qq377) qq358 :); have qq381 := (fun
     (qq360 : qq361 ≤ qq30) => have qq379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq21 (@HeckeWeil.Money.payLeft 2 _ qq375 qq278 qq21 (@HeckeWeil.Money.payRight 2 qq361 qq369 qq359 qq21
     (HeckeWeil.Money.payLeaf 2 2 qq21)))) (@HeckeWeil.Money.payRight 1 qq278 _ _ qq30 (@HeckeWeil.Money.payRight 1 qq269 qq282 qq277 qq30 (@HeckeWeil.Money.payLeaf 1 1 qq30))) qq360 :); have qq380 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq366 qq374) (HeckeWeil.Money.stepTL _ _ _ qq378 qq379) :); (HeckeWeil.Money.crash _ qq380 :) :); (HeckeWeil.Money.refuteLe _ _ qq381 :)
   let qq384 := log qq28
   let qq385 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq384
   have qq390 := fun (qq383 : qq385 < qq33) (qq386 : 0 < qq30) => have qq389 := (fun (qq387 : qq30 ≤ qq359) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq30 qq33 (HeckeWeil.Money.Bridge.right qq30) _ qq359 qq385
     (@HeckeWeil.Money.Bridge.dyadic _ qq28 qq384 (@HeckeWeil.Money.Bridge.right qq28) 2) qq386 qq387) qq383 :); (HeckeWeil.Money.refuteLe _ _ qq389 :)
   let qq392 := log qq27
   let qq393 := log (HeckeWeil.Money.NormLemma.qp 1 0) + qq19
   have qq414 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 qq16
   have qq415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq414
   let qq416 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 qq14
   let qq417 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq392
   let qq418 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq8
   let qq419 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq384 + qq418
   let qq420 := qq417 + qq419
   let qq421 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq420
   have qq422 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (HeckeWeil.Money.payRight _ _ _ qq416 _ qq415)
   let qq423 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq19
   let qq424 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22
   let qq425 := qq423 + qq424
   let qq426 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq25
   let qq427 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq33
   let qq428 := qq426 + qq427
   let qq429 := qq425 + qq428
   let qq430 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq38
   let qq431 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq430
   let qq432 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq41
   let qq433 := qq432 + (HeckeWeil.Money.scale 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq43 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq434 := qq431 + qq433
   let qq435 := qq429 + qq434
   let qq436 := HeckeWeil.Money.scale 0 qq16
   let qq437 := qq416 + (qq436 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let qq438 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999247782008155581060821767994049556144801710080000 qq16 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq439 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 10000 (qq437 + qq421 + qq435)
     (qq416 + qq438 + qq421 + qq435) qq16 (HeckeWeil.Money.payLeft _ _ _ qq435 _ qq422)
   have qq440 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq392
   have qq441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq419 _ qq440)
   have qq442 := HeckeWeil.Money.payLeft _ _ _ qq435 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq441)
   have qq444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq392) _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ qq418 qq384
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq384))
   have qq445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq444
   have qq446 := HeckeWeil.Money.payLeft _ _ _ qq435 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq445)
   let qq447 := HeckeWeil.Money.scale 0 qq384
   let qq448 := qq447 + qq418
   have qq449 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ (HeckeWeil.Money.payLeft _ _ _ qq448 _ qq440)
   have qq450 := HeckeWeil.Money.payLeft _ _ _ qq435 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq449)
   have qq452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq448 qq417 qq8
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq418 qq447 qq8
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq8)))
   have qq453 := HeckeWeil.Money.payLeft _ _ _ qq435 _ (HeckeWeil.Money.payRight _ _ _ qq437 _ qq452)
   have qq454 := HeckeWeil.Money.payLeaf 0 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999548669204893348636493060796429733686881026048 qq16
   have qq455 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq454
   let qq456 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + (qq417 + (qq447 + HeckeWeil.Money.scale 0 qq8))
   have qq457 := HeckeWeil.Money.payLeft _ _ _ qq456 _ (HeckeWeil.Money.payRight _ _ _ qq416 _ qq455)
   let qq458 := HeckeWeil.Money.scale 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999548669204893348636493060796429733686881026048 qq16
   let qq459 := qq458 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let qq460 := qq416 + qq459
   have qq461 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 6 (qq437 + qq456 + qq435) (qq460 + qq456 + qq435) qq16
     (HeckeWeil.Money.payLeft _ _ _ qq435 _ qq457)
   have qq463 := HeckeWeil.Money.payLeft _ _ _ qq434 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq425 _ qq428 qq19
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq423 _ qq424 qq19
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq19)))
   let qq464 := qq417 + qq448
   let qq465 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq464
   let qq466 := qq460 + qq465
   have qq469 := HeckeWeil.Money.payLeft _ _ _ qq465 _
     (@HeckeWeil.Money.payLeft 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 _ qq416 qq459 qq14
     (@HeckeWeil.Money.payRight 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 qq80 _ _ qq14
     (@HeckeWeil.Money.payLeaf 0 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905395200 qq14)))
   let qq470 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq19 + qq424 + qq428
   let qq471 := qq470 + qq434
   let qq472 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq80 + qq459 + qq465
   have qq473 := HeckeWeil.Money.payScale 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 100 (qq472 + qq471) (qq466 + qq471) qq14
     (HeckeWeil.Money.payLeft _ _ _ qq471 _ qq469)
   have qq474 := HeckeWeil.Money.payLeaf 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq43
   have qq475 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq474
   have qq476 := HeckeWeil.Money.payRight _ _ _ qq431 _ (HeckeWeil.Money.payRight _ _ _ qq432 _ qq475)
   have qq477 := HeckeWeil.Money.payRight _ _ _ qq472 _ (HeckeWeil.Money.payRight _ _ _ qq470 _ qq476)
   have qq479 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq480 := HeckeWeil.Money.payLeft _ _ _ qq459 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq479)
   let qq481 := HeckeWeil.Money.scale 170039098750392950192648291333654575264563199999999999999999999999999999999999999999999999999999998496466677901375424370549866506252822229658107904 qq43
   let qq482 := qq432 + (qq481 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq483 := qq470 + (qq431 + qq482)
   have qq484 := HeckeWeil.Money.payLeft _ _ _ qq483 _ (HeckeWeil.Money.payLeft _ _ _ qq465 _ qq480)
   let qq485 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq80
   let qq486 := qq485 + qq459
   let qq487 := qq486 + qq465
   let qq488 := qq487 + qq483
   have qq489 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq488 (qq472 + qq483) 1 qq484
   have qq490 := HeckeWeil.Money.payLeft _ _ _ qq465 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq459 _ qq485 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq458 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have qq491 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq488 (qq485 + (qq458 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq465 + qq483)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq483 _ qq490)
   have qq493 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq494 := HeckeWeil.Money.payRight _ _ _ qq432 _ (HeckeWeil.Money.payRight _ _ _ qq481 _ qq493)
   have qq495 := HeckeWeil.Money.payRight _ _ _ qq470 _ (HeckeWeil.Money.payRight _ _ _ qq431 _ qq494)
   have qq497 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have qq498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq497
   have qq499 := HeckeWeil.Money.payRight _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq498)
   let qq500 := qq481 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq501 := qq431 + (qq432 + qq500)
   have qq502 := HeckeWeil.Money.payLeft _ _ _ (qq470 + qq501) _ qq499
   have qq504 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq505 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ qq504
   have qq506 := HeckeWeil.Money.payRight _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq505)
   have qq507 := HeckeWeil.Money.payLeft _ _ _ (qq429 + qq501) _ qq506
   have qq508 := HeckeWeil.Money.payLeft _ _ _ qq501 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq425 _ qq428 qq19
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq423 _ qq424 qq19
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq19)))
   have qq509 := HeckeWeil.Money.payRight _ _ _ (qq486 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925628906732860452240835235923535035008811008 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq464)) _ qq508
   have qq510 := HeckeWeil.Money.payLeft _ _ _ qq501 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq425 _ qq428 qq22
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq424 _ qq423 qq22
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22)))
   let qq511 := qq486 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq464)
   have qq515 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq516 := qq182 + qq500
   have qq517 := HeckeWeil.Money.payLeft _ _ _ qq516 _ (HeckeWeil.Money.payLeft _ _ _ qq430 _ qq515)
   let qq518 := qq423 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 qq22
   let qq519 := qq518 + qq428
   have qq520 := HeckeWeil.Money.payRight _ _ _ qq511 _ (HeckeWeil.Money.payRight _ _ _ qq519 _ qq517)
   have qq521 := HeckeWeil.Money.payRight _ _ _ qq519 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq516 _ qq431 qq41 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq182 qq432 qq500 qq41
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq41)))
   have qq522 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq520 (HeckeWeil.Money.payRight _ _ _ qq511 _ qq521)
   have qq523 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq38
   have qq524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq523
   have qq525 := HeckeWeil.Money.payRight _ _ _ qq519 _ (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq524)
   have qq527 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq528 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ qq527
   have qq529 := HeckeWeil.Money.payRight _ _ _ qq486 _ (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq528)
   let qq530 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq38
   let qq531 := qq519 + (qq530 + qq516)
   let qq532 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq464
   let qq533 := qq486 + qq532 + qq531
   have qq534 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq533 (qq511 + qq531) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq531 _ qq529)
   have qq535 := HeckeWeil.Money.payLeft _ _ _ qq532 _ (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 qq485 _ qq459 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ qq80 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
   let qq536 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq80 + qq459 + qq532
   have qq537 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq533 (qq536 + qq531) 1
     (HeckeWeil.Money.payLeft _ _ _ qq531 _ qq535)
   have qq539 := HeckeWeil.Money.payRight _ _ _ qq182 _ (HeckeWeil.Money.payRight _ _ _ qq481 _ qq493)
   have qq540 := HeckeWeil.Money.payRight _ _ _ qq519 _ (HeckeWeil.Money.payRight _ _ _ qq530 _ qq539)
   have qq541 := HeckeWeil.Money.payRight _ _ _ qq519 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq482 qq530 qq41 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq182 qq432 _ qq41
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq41)))
   have qq543 := HeckeWeil.Money.payLeaf 0 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 qq14
   have qq544 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ qq543
   have qq545 := HeckeWeil.Money.payLeft _ _ _ qq532 _ (HeckeWeil.Money.payLeft _ _ _ qq459 _ qq544)
   have qq546 := HeckeWeil.Money.payLeft _ _ _ (qq519 + (qq530 + qq482)) _ qq545
   have qq548 := HeckeWeil.Money.payLeaf 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999548669204893348636493060796429733686881026048 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq16
   have qq549 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq548
   let qq550 := HeckeWeil.Money.scale 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 qq14
   let qq551 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + qq550
   have qq552 := HeckeWeil.Money.payLeft _ _ _ qq532 _ (HeckeWeil.Money.payRight _ _ _ qq551 _ qq549)
   let qq553 := qq530 + qq433
   have qq554 := HeckeWeil.Money.payLeft _ _ _ (qq519 + qq553) _ qq552
   have qq558 := HeckeWeil.Money.payLeft _ _ _ qq553 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq428 qq518 qq33
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ qq427 qq426 qq33
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq33)))
   let qq559 := qq551 + qq438
   let qq560 := qq559 + qq532
   have qq561 := HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq562 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ qq561
   have qq563 := HeckeWeil.Money.payRight _ _ _ qq559 _ (HeckeWeil.Money.payLeft _ _ _ qq464 _ qq562)
   let qq564 := HeckeWeil.Money.scale 0 qq33
   let qq565 := qq426 + qq564
   let qq566 := qq518 + qq565 + qq553
   have qq567 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 2 (qq560 + qq566)
     (qq559 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq464) + qq566) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq566 _ qq563)
   have qq568 := HeckeWeil.Money.payRight _ _ _ qq417 _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq447 _ qq418 qq384
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq384))
   have qq569 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ qq568
   have qq570 := HeckeWeil.Money.payLeft _ _ _ qq566 _ (HeckeWeil.Money.payRight _ _ _ qq559 _ qq569)
   have qq572 := HeckeWeil.Money.payLeft _ _ _ qq565 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq424 _ qq423 qq22
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq22))
   have qq573 := HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 (qq425 + qq565) (qq518 + qq565) qq553 qq22 qq572
   let qq574 := qq559 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq420)
   have qq575 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq33
   have qq576 := HeckeWeil.Money.payRight _ _ _ qq425 _ (HeckeWeil.Money.payRight _ _ _ qq426 _ qq575)
   have qq577 := HeckeWeil.Money.payRight _ _ _ qq574 _ (HeckeWeil.Money.payLeft _ _ _ qq553 _ qq576)
   let qq579 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq430 + qq433
   have qq580 := HeckeWeil.Money.payLeft _ _ _ qq579 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq428 _ qq425 qq25 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq426 _ qq427 qq25
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq25)))
   have qq582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq497
   have qq583 := HeckeWeil.Money.payRight _ _ _ qq559 _ (HeckeWeil.Money.payLeft _ _ _ qq420 _ qq582)
   let qq584 := qq425 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq25 + qq427)
   let qq585 := qq584 + qq579
   have qq586 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 589709341873986357182028194679254310453248 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq586
   have qq588 := HeckeWeil.Money.payRight _ _ _ qq559 _ (HeckeWeil.Money.payLeft _ _ _ qq420 _ qq587)
   let qq589 := qq559 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850146110972990198521535627004590483270795264 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq420)
   have qq590 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1
     (qq559 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq420) + qq585) (qq589 + qq585) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq585 _ qq588)
   have qq591 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq590 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq585 _ qq589 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq579 qq434 qq584 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq431 qq433 _ (HeckeWeil.Money.payLeft _ _ _ qq430 _ qq515))))
   have qq592 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq596 := HeckeWeil.Money.payLeft _ _ _ qq434 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq428 _ qq425 qq25 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq426 _ qq427 qq25
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq25)))
   let qq597 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq550 + qq438 + qq421
   have qq598 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq551 qq438 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq550 _
     (@HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let qq599 := qq584 + qq434
   have qq600 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq597 _ qq596) (HeckeWeil.Money.payLeft _ _ _ qq599 _ qq598)
   have qq601 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999850146110972990198521535627004590483270795264 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq602 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ qq601
   have qq603 := HeckeWeil.Money.payRight _ _ _ qq559 _ (HeckeWeil.Money.payLeft _ _ _ qq420 _ qq602)
   let qq604 := qq589 + qq599
   have qq605 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq604 (qq559 + qq421 + qq599) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq599 _ qq603)
   have qq606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq600 (HeckeWeil.Money.payNeg _ _ _ _ qq605)
   have qq607 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq597 + qq435) qq604 qq331 qq606
   have qq608 := HeckeWeil.Money.payLeft _ _ _ qq421 _ (@HeckeWeil.Money.payLeft 1733 _ qq416 qq438 qq14 (@HeckeWeil.Money.payRight 1733 qq550 _ _ qq14
     (@HeckeWeil.Money.payLeaf 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 1733 qq14)))
   have qq614 := fun (qq391 : qq392 = HeckeWeil.Money.scale 10000 qq16 → qq384 = -qq392 → qq8 = HeckeWeil.Money.scale 6 qq16 → qq19 = -qq8 → qq43 = HeckeWeil.Money.scale 100 qq14 → qq22 = qq393 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) → 0 < qq14 → qq43 ≤ qq16 → qq33 ≤ qq385 → qq22 < qq33 → 1 < HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq394 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq331 ≤ qq14) (qq395 : qq38 ≤ qq25) (qq396 : qq22 < qq33) (qq397 : qq38 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq41) (qq398 : qq22 = qq393)
     (qq399 : qq43 ≤ qq16) (qq400 : 0 < qq14) (qq401 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq41)
     (qq402 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq403 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq404 : log 1 = 0) (qq405 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq406 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq407 : qq43 = HeckeWeil.Money.scale 100 qq14) (qq408 : qq19 = -qq8) (qq409 : qq8 = HeckeWeil.Money.scale 6 qq16) (qq410 : qq384 = -qq392) (qq411 : qq392 = HeckeWeil.Money.scale 10000 qq16) (qq412 : @LT.lt ℝ _ 0 1) =>
     have qq443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq439 qq442 (HeckeWeil.Money.flipEq _ _ qq411) :); have qq451 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq446 (HeckeWeil.Money.payNeg _ _ _ _ qq450) (HeckeWeil.Money.weakenEq _ _ qq410) :);
     have qq462 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq453 qq461 (HeckeWeil.Money.weakenEq _ _ qq409) :); have qq467 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ qq8
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ qq435 qq8
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 qq456 _ qq460 qq8 qq452)))
     (HeckeWeil.Money.payRight _ _ _ qq466 _ qq463) (HeckeWeil.Money.flipEq _ _ qq408) :); have qq468 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq443 qq451) (HeckeWeil.Money.stepLL _ _ _ qq462 qq467) :);
     have qq478 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq473 qq477 (HeckeWeil.Money.flipEq _ _ qq407) :); have qq492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq489 qq491 (@HeckeWeil.Money.flipEq _ _ qq406) :);
     have qq496 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq483 _ qq490) (HeckeWeil.Money.payRight _ _ _ qq487 _ qq495) (@HeckeWeil.Money.flipEq _ _ qq405) :); have qq503 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) qq502 (HeckeWeil.Money.flipEq _ _ qq404) :); have qq512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq507 qq509)
     (HeckeWeil.Money.payRight _ _ _ qq511 _ qq510) (HeckeWeil.Money.flipEq _ _ qq398) :); have qq513 := (HeckeWeil.Money.stepLL _ _ _ qq496 (HeckeWeil.Money.stepLL _ _ _ qq503 qq512) :); have qq514 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq478 qq492) qq513 :); have qq526 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq522 (HeckeWeil.Money.payRight _ _ _ qq511 _ qq525) (@HeckeWeil.Money.flipEq qq38 _ qq397) :);
     have qq538 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq534 qq537 qq402 :); have qq542 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq536 _ qq540) (HeckeWeil.Money.payRight _ _ _ qq536 _ qq541) qq401 :);
     have qq547 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 8501954937519647509632414566682728763228159999999999999999999999999999999999999999999999999999999924823333895068771218527493325312641111482905393467 _) qq546 qq400 :);
     have qq555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 _ _ _ qq43
     (@HeckeWeil.Money.payRight 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 _ _ qq519 qq43
     (@HeckeWeil.Money.payRight 85019549375196475096324145666827287632281599999999999999999999999999999999999999999999999999999999248233338950687712185274933253126411114829053952 qq433 qq482 qq530 qq43
     (HeckeWeil.Money.payRight _ _ _ qq432 _ qq475)))) qq554 qq399 :); have qq556 := (HeckeWeil.Money.stepLT _ _ _ qq542 (HeckeWeil.Money.stepTL _ _ _ qq547 qq555) :); have qq557 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq526 qq538) qq556 :); have qq578 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq574 _ qq573) qq577 qq396 :); have qq581 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq574 qq38 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq553 qq429 qq38
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq530 qq433 qq38 qq524))) (HeckeWeil.Money.payRight _ _ _ qq574 _ qq580) qq395 :); have qq609 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq607
     (HeckeWeil.Money.payLeft _ _ _ qq435 _ qq608) qq394 :); have qq613 := (fun (qq413 : qq33 ≤ qq385) => have qq571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq560 _ qq558)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq567 qq570) qq413 :); have qq593 := (qq391 qq411 qq410 qq409 qq408 qq407 qq398 qq403 qq400 qq399 qq413 qq396 :); have qq594 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _
     (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq592 1) qq412 qq593 :); have qq595 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq585 _ qq583) qq591 qq594 :); have qq610 := (HeckeWeil.Money.stepLT _ _ _ qq581 (HeckeWeil.Money.stepTL _ _ _ qq595 qq609) :); have qq611 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq571 qq578) qq610 :); have qq612 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq468 qq514) (HeckeWeil.Money.stepTT _ _ _ qq557 qq611) :); (HeckeWeil.Money.crash _ qq612 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq613 :)
   let qq627 := HeckeWeil.Money.scale 3862 qq392
   let qq628 := HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq627
   have qq629 := HeckeWeil.Money.payLeft _ _ _ qq628 _ (HeckeWeil.Money.payLeaf 0 38620000 qq16)
   let qq630 := HeckeWeil.Money.scale 3859682800 qq14
   let qq631 := HeckeWeil.Money.scale 6931 1 + qq630
   let qq632 := HeckeWeil.Money.scale 3862 qq8 + HeckeWeil.Money.scale 3862 qq19
   let qq633 := HeckeWeil.Money.scale 3862 qq384 + qq632
   let qq634 := HeckeWeil.Money.scale 3862 qq22
   let qq635 := HeckeWeil.Money.scale 3862 qq33
   let qq636 := HeckeWeil.Money.scale 38596828 qq43
   let qq637 := qq635 + qq636
   let qq638 := qq634 + qq637
   let qq639 := qq633 + qq638
   have qq640 := HeckeWeil.Money.payLeft _ _ _ qq639 _ (HeckeWeil.Money.payRight _ _ _ qq631 _ qq629)
   let qq641 := qq631 + (qq436 + qq628)
   let qq642 := HeckeWeil.Money.scale 38620000 qq16
   let qq643 := qq642 + qq628
   have qq644 := HeckeWeil.Money.payScale 3862 10000 (qq641 + qq639) (qq631 + qq643 + qq639) qq16 qq640
   have qq645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 3862 3862 qq392)
   have qq646 := HeckeWeil.Money.payRight _ _ _ qq631 _ (HeckeWeil.Money.payRight _ _ _ qq436 _ qq645)
   have qq648 := HeckeWeil.Money.payRight _ _ _ (qq631 + (qq436 + (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7724 qq392))) _ (@HeckeWeil.Money.payLeft 3862 _ qq633 qq638 qq384
     (@HeckeWeil.Money.payLeft 3862 qq447 _ qq632 qq384 (@HeckeWeil.Money.payLeaf 0 3862 qq384)))
   have qq650 := HeckeWeil.Money.payLeft _ _ _ qq638 _ (@HeckeWeil.Money.payRight 3862 _ qq632 qq447 qq8 (@HeckeWeil.Money.payLeft 3862 _ _ _ qq8 (@HeckeWeil.Money.payLeaf 0 3862 qq8)))
   let qq651 := qq447 + (HeckeWeil.Money.scale 0 qq8 + HeckeWeil.Money.scale 3862 qq19) + qq638
   have qq652 := HeckeWeil.Money.payLeft _ _ _ qq651 _ (@HeckeWeil.Money.payRight 23172 _ _ qq631 qq16 (@HeckeWeil.Money.payLeft 23172 qq436 _ qq628 qq16 (@HeckeWeil.Money.payLeaf 0 23172 qq16)))
   let qq653 := HeckeWeil.Money.scale 23172 qq16
   let qq654 := qq653 + qq628
   let qq655 := qq631 + qq654
   have qq656 := HeckeWeil.Money.payScale 3862 6 (qq641 + qq651) (qq655 + qq651) qq16 qq652
   have qq659 := HeckeWeil.Money.payLeft _ _ _ qq638 _ (@HeckeWeil.Money.payRight 3862 qq632 _ qq447 qq19 (@HeckeWeil.Money.payRight 3862 _ _ _ qq19 (@HeckeWeil.Money.payLeaf 3862 3862 qq19)))
   let qq661 := qq447 + (HeckeWeil.Money.scale 3862 qq8 + HeckeWeil.Money.scale 7724 qq19)
   let qq662 := qq661 + qq638
   have qq663 := HeckeWeil.Money.payLeft _ _ _ qq662 _ (@HeckeWeil.Money.payLeft 3859682800 _ qq631 qq654 qq14 (@HeckeWeil.Money.payRight 3859682800 qq80 qq630 _ qq14 (@HeckeWeil.Money.payLeaf 0 3859682800 qq14)))
   let qq664 := HeckeWeil.Money.scale 6931 1 + qq80
   let qq665 := qq664 + qq654
   have qq666 := HeckeWeil.Money.payScale 38596828 100 (qq665 + qq662) (qq655 + qq662) qq14 qq663
   have qq667 := HeckeWeil.Money.payRight _ _ _ qq661 _ (@HeckeWeil.Money.payRight 38596828 qq637 _ qq634 qq43 (@HeckeWeil.Money.payRight 38596828 qq636 _ qq635 qq43 (@HeckeWeil.Money.payLeaf 38596828 38596828 qq43)))
   have qq669 := HeckeWeil.Money.payRight _ _ _ qq664 _ (@HeckeWeil.Money.payRight 3862 _ qq628 qq653 _ (@HeckeWeil.Money.payLeft 3862 _ _ qq627 _ (@HeckeWeil.Money.payLeaf 13862 3862 _)))
   let qq670 := qq447 + qq632
   let qq671 := qq635 + HeckeWeil.Money.scale 77193656 qq43
   let qq672 := qq634 + qq671
   have qq673 := HeckeWeil.Money.payLeft _ _ _ (qq670 + qq672) _ qq669
   have qq674 := HeckeWeil.Money.payLeft _ _ _ qq672 _ (@HeckeWeil.Money.payRight 3862 qq632 _ qq447 qq19 (@HeckeWeil.Money.payRight 3862 _ _ _ qq19 (@HeckeWeil.Money.payLeaf 3862 3862 qq19)))
   have qq675 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq673 (HeckeWeil.Money.payRight _ _ _ qq665 _ qq674)
   let qq676 := qq653 + (HeckeWeil.Money.scale 13862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq627)
   let qq677 := qq664 + qq676
   have qq678 := HeckeWeil.Money.payRight _ _ _ qq677 _ (@HeckeWeil.Money.payRight 3862 qq672 _ qq670 qq22 (@HeckeWeil.Money.payLeft 3862 qq634 _ qq671 qq22 (@HeckeWeil.Money.payLeaf 3862 3862 qq22)))
   let qq681 := HeckeWeil.Money.scale 7724 qq22
   let qq682 := qq670 + (qq681 + qq671)
   have qq683 := HeckeWeil.Money.payLeft _ _ _ qq682 _ (@HeckeWeil.Money.payLeft 6931 _ qq664 qq676 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq80 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let qq684 := HeckeWeil.Money.scale 0 1 + qq80
   let qq685 := qq684 + qq676 + qq682
   have qq686 := HeckeWeil.Money.payScale 1 6931 qq685 (qq677 + qq682) 1 qq683
   have qq687 := HeckeWeil.Money.payLeaf 13862 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq688 := HeckeWeil.Money.payRight _ _ _ qq653 _ (HeckeWeil.Money.payLeft _ _ _ qq627 _ qq687)
   have qq689 := HeckeWeil.Money.payLeft _ _ _ qq682 _ (HeckeWeil.Money.payRight _ _ _ qq684 _ qq688)
   let qq690 := HeckeWeil.Money.scale 23862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq627
   let qq691 := qq653 + qq690
   have qq692 := HeckeWeil.Money.payScale 1 10000 qq685 (qq684 + qq691 + qq682) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq689
   have qq694 := HeckeWeil.Money.payLeft _ _ _ qq682 _ (@HeckeWeil.Money.payLeft 3859682800 qq684 _ qq691 qq14 (@HeckeWeil.Money.payRight 3859682800 qq80 qq630 _ qq14 (@HeckeWeil.Money.payLeaf 0 3859682800 qq14)))
   have qq696 := HeckeWeil.Money.payRight _ _ _ qq681 _ (@HeckeWeil.Money.payRight 38596828 qq636 _ qq635 qq43 (@HeckeWeil.Money.payLeaf 38596828 38596828 qq43))
   let qq697 := HeckeWeil.Money.scale 0 1 + qq630
   have qq698 := HeckeWeil.Money.payRight _ _ _ (qq697 + qq691) _ (HeckeWeil.Money.payRight _ _ _ qq670 _ qq696)
   have qq699 := HeckeWeil.Money.payLeft _ _ _ (qq670 + (qq681 + qq637)) _ (@HeckeWeil.Money.payRight 38596828 qq691 _ qq697 qq16 (@HeckeWeil.Money.payLeft 38596828 qq653 qq642 qq690 qq16 (@HeckeWeil.Money.payLeaf 23172 38596828 qq16)))
   have qq702 := HeckeWeil.Money.payRight _ _ _ qq670 _ (@HeckeWeil.Money.payRight 3862 _ qq637 qq681 qq33 (@HeckeWeil.Money.payLeft 3862 qq564 qq635 qq636 qq33 (@HeckeWeil.Money.payLeaf 0 3862 qq33)))
   let qq703 := qq697 + (qq642 + qq690)
   have qq704 := HeckeWeil.Money.payRight _ _ _ qq697 _ (@HeckeWeil.Money.payRight 7724 qq690 _ qq642 _ (@HeckeWeil.Money.payLeft 7724 _ _ qq627 _ (@HeckeWeil.Money.payLeaf 23862 7724 _)))
   let qq705 := qq564 + qq636
   let qq706 := qq681 + qq705
   let qq707 := qq670 + qq706
   let qq708 := qq697 + (qq642 + (HeckeWeil.Money.scale 31586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq627))
   have qq709 := HeckeWeil.Money.payScale 3862 2 (qq703 + qq707) (qq708 + qq707) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq707 _ qq704)
   have qq710 := HeckeWeil.Money.payLeft _ _ _ qq706 _ (@HeckeWeil.Money.payLeft 3862 qq447 _ qq632 qq384 (@HeckeWeil.Money.payLeaf 0 3862 qq384))
   have qq711 := HeckeWeil.Money.payRight 3862 qq707 (qq633 + qq706) qq708 qq384 qq710
   have qq713 := HeckeWeil.Money.payLeft _ _ _ qq705 _ (HeckeWeil.Money.payLeaf 3862 3862 qq22)
   have qq714 := HeckeWeil.Money.payRight 3862 (qq634 + qq705) qq706 qq633 qq22 qq713
   have qq715 := HeckeWeil.Money.payLeft _ _ _ qq636 _ (HeckeWeil.Money.payLeaf 0 3862 qq33)
   have qq716 := HeckeWeil.Money.payRight _ _ _ qq633 _ (HeckeWeil.Money.payRight _ _ _ qq634 _ qq715)
   have qq718 := HeckeWeil.Money.payRight _ _ _ qq697 _ (@HeckeWeil.Money.payRight 13862 qq628 _ qq642 _ (@HeckeWeil.Money.payLeft 13862 _ _ qq627 _ (@HeckeWeil.Money.payLeaf 17724 13862 _)))
   have qq719 := HeckeWeil.Money.payScale 6931 2 (qq697 + qq643 + qq639) (qq708 + qq639) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq639 _ qq718)
   have qq720 := HeckeWeil.Money.payLeft _ _ _ qq630 _ (HeckeWeil.Money.payLeaf 0 6931 1)
   have qq721 := HeckeWeil.Money.payLeft 6931 qq697 qq631 qq643 1 qq720
   have qq726 := fun (qq615 : qq392 = HeckeWeil.Money.scale 10000 qq16) (qq616 : qq384 = -qq392) (qq617 : qq8 = HeckeWeil.Money.scale 6 qq16) (qq618 : qq19 = -qq8) (qq619 : qq43 = HeckeWeil.Money.scale 100 qq14) (qq620 : qq22 = qq393)
     (qq621 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq622 : 0 < qq14) (qq623 : qq43 ≤ qq16) (qq624 : qq33 ≤ qq385) (qq625 : qq22 < qq33) =>
     have qq647 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq644 (HeckeWeil.Money.payLeft _ _ _ qq639 _ qq646) (HeckeWeil.Money.flipEq _ _ qq615) :); have qq649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq648 (@HeckeWeil.Money.payNeg 3862 _ _ qq392
     (@HeckeWeil.Money.payLeft 3862 qq641 _ _ qq392 qq646)) (HeckeWeil.Money.weakenEq _ _ qq616) :); have qq657 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq641 _ qq650) qq656
     (HeckeWeil.Money.weakenEq _ _ qq617) :); have qq658 := (HeckeWeil.Money.stepLL _ _ _ qq647 (HeckeWeil.Money.stepLL _ _ _ qq649 qq657) :); have qq660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 3862 _ _ qq8
     (@HeckeWeil.Money.payRight 3862 qq651 _ qq655 qq8 qq650)) (HeckeWeil.Money.payRight _ _ _ qq655 _ qq659) (HeckeWeil.Money.flipEq _ _ qq618) :); have qq668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq666
     (HeckeWeil.Money.payRight _ _ _ qq665 _ qq667) (HeckeWeil.Money.flipEq _ _ qq619) :); have qq679 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq675 qq678 (HeckeWeil.Money.flipEq _ _ qq620) :); have qq680 := (HeckeWeil.Money.stepLL _ _ _ qq660
     (HeckeWeil.Money.stepLL _ _ _ qq668 qq679) :); have qq693 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq686 qq692 qq621 :); have qq695 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3859682800 _) qq694 qq622 :);
     have qq700 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq698 qq699 qq623 :); have qq701 := (HeckeWeil.Money.stepTT _ _ _ qq693 (HeckeWeil.Money.stepTL _ _ _ qq695 qq700) :); have qq712 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq703 _ qq702) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq709 qq711) qq624 :); have qq717 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq708 _ qq714)
     (HeckeWeil.Money.payRight _ _ _ qq708 _ qq716) qq625 :); have qq725 := (fun (qq626 : HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have qq722 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq719
     (HeckeWeil.Money.payLeft _ _ _ qq639 _ qq721) qq626 :); have qq723 := (HeckeWeil.Money.stepLT _ _ _ qq712 (HeckeWeil.Money.stepTL _ _ _ qq717 qq722) :); have qq724 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq658 qq680) (HeckeWeil.Money.stepTT _ _ _ qq701 qq723) :); (HeckeWeil.Money.crash _ qq724 :) :); (HeckeWeil.Money.refuteLe _ _ qq725 :)
   have qq727 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq732 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq106
   have qq733 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq732)
   let qq734 := qq24 + qq342
   let qq735 := qq734 + qq300
   have qq736 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266 235883736749594542872811277871701724181295734 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq737 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1)) _ qq736
   have qq738 := HeckeWeil.Money.payRight _ _ _ qq18 _ (HeckeWeil.Money.payLeft _ _ _ qq61 _ qq737)
   let qq739 := qq18 + qq62
   have qq740 := HeckeWeil.Money.payScale 117941868374797271436405638935850862090647867 2
     (qq18 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279974999999999999999999999999999999999999999999999999999999999934257446710874688858876025844182381546704266 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + qq61) + qq735) (qq739 + qq735) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq735 _ qq738)
   have qq741 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq740 (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq735 _ qq739 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 qq300 qq45 qq734 _
     (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ qq40 qq44 _ (HeckeWeil.Money.payLeft _ _ _ qq39 _ qq181))))
   let qq746 := HeckeWeil.Money.scale 17724 qq33
   let qq747 := HeckeWeil.Money.scale 17724 qq22 + qq746
   let qq748 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq747
   have qq749 := HeckeWeil.Money.payScale 1 10000 qq748 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq747) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
   have qq751 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payLeft 17724 qq258 _ qq746 qq22 (@HeckeWeil.Money.payLeaf 0 17724 qq22))
   have qq752 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 17724 qq746 _ qq258 qq33
     (@HeckeWeil.Money.payLeaf 17724 17724 qq33))
   let qq754 := qq258 + qq746
   have qq755 := HeckeWeil.Money.payScale 17724 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq754) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq754) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payRight 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 37724 17724 _)))
   have qq756 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq755 (@HeckeWeil.Money.payRight 17724 qq754 qq747 _ qq22 (@HeckeWeil.Money.payLeft 17724 qq258 _ qq746 qq22 (@HeckeWeil.Money.payLeaf 0 17724 qq22)))
   have qq758 := HeckeWeil.Money.payScale 6931 4 qq748 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq747) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 27724 _ _ qq747 _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 27724 _)))
   have qq762 := fun (qq742 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq743 : qq22 < qq33) (qq744 : qq33 < HeckeWeil.Money.scale 1 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + qq22) => have qq750 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6931 _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (HeckeWeil.Money.payLeaf 0 6931 1)))) qq749 qq742 :); have qq753 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq751 qq752 qq743 :); have qq757 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq752 qq756 qq744 :); have qq761 := (fun
     (qq745 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq759 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq758 (@HeckeWeil.Money.payLeft 6931 _ _ qq747 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (HeckeWeil.Money.payLeaf 0 6931 1))) qq745 :); have qq760 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq750 qq753) (HeckeWeil.Money.stepTT _ _ _ qq757 qq759) :); (HeckeWeil.Money.crash _ qq760 :) :);
     (HeckeWeil.Money.refuteLt _ _ qq761 :)
   have qq766 := HeckeWeil.Money.payRight _ _ _ qq24 _ (@HeckeWeil.Money.payRight 1733 _ _ qq26 qq32 (@HeckeWeil.Money.payLeft 1733 qq117 _ qq34 qq32 (@HeckeWeil.Money.payLeaf 0 1733 qq32)))
   have qq767 := HeckeWeil.Money.payRight _ _ _ (qq18 + (HeckeWeil.Money.scale 1701411834604692317316873037158841057279975000000000000000000000000000000000000000000000000000000000170141183460469231731687303715884105728000000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 117941868374797271436405638935850862090647867 (log 1) + (qq54 + qq10))) _ (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq766)
   have qq768 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq5) (HeckeWeil.Money.DB.evenPos _ 4 qq173)
   have qq773 := fun (qq1 : (¬qq4 ≤ 1 / ParamV.P u ^ 4 :)) => have qq149 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq148 qq1) :); have qq150 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.stepLT _ _ _ qq125 qq149) :); have qq151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq115 qq124 (HeckeWeil.Money.weakenEq _ _ qq150) :); have qq178 := (HeckeWeil.Money.stepLL _ _ _ qq112
     (HeckeWeil.Money.stepLL _ _ _ qq151 qq177) :); have qq179 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq101 qq105) qq178 :); have qq180 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ qq58 qq89) qq179 :); have qq217 := (HeckeWeil.Money.protectCut _ qq213 (HeckeWeil.Money.stepLT _ _ _ qq125 qq149) qq216 :); have qq219 := (HeckeWeil.Money.protectCut _ qq205
     (HeckeWeil.Money.DB.rpLog _ _ _ qq206 qq207) qq217 qq218 :); have qq220 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq219) :); have qq221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq188
     (HeckeWeil.Money.payRight _ _ _ qq163 _ qq191) qq220 :); have qq296 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq221 qq234) qq295 :); have qq314 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right qq37) _ _ _ (HeckeWeil.Money.Bridge.right qq14) qq219 qq313 :); have qq315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ _ qq257 qq38
     (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090647867 _ qq251 _ qq38 (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090647867 _ qq225 qq44 qq38 qq190))) qq301 qq314 :);
     have qq335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq332 (HeckeWeil.Money.payLeft _ _ _ qq330 _ qq334) (@HeckeWeil.Money.Bridge.tangent _ qq14 qq25 (HeckeWeil.Money.Bridge.right qq14) 128 qq217) :);
     have qq355 := (HeckeWeil.Money.protectCut _ qq354 (HeckeWeil.Money.stepLT _ _ _ qq125 qq149) (HeckeWeil.Money.relax _ _ qq217) :); have qq728 := (HeckeWeil.Money.protectCut _ qq614 (HeckeWeil.Money.protectCut _ qq726)
     (@HeckeWeil.Money.Bridge.tangent _ qq14 qq25 (HeckeWeil.Money.Bridge.right qq14) 128 qq217) qq314 qq293 (HeckeWeil.Money.DB.mulLogP _ _ qq219)
     (HeckeWeil.Money.DB.mulLogP _ _ qq175) qq253 qq217 qq247 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) qq727 (HeckeWeil.Money.DB.powLog qq13 100) (log_inv qq7) (HeckeWeil.Money.DB.powLog
     (ParamV.P u) 6) (log_inv qq27) (HeckeWeil.Money.DB.powLog (ParamV.P u) 10000) HeckeWeil.Money.DB.onePos :); have qq729 := (HeckeWeil.Money.protectCut _ qq382 (HeckeWeil.Money.NormLemma.rr qq29) (HeckeWeil.Money.NormLemma.rr qq30)
     (HeckeWeil.Money.protectCut _ qq390 qq728 qq355) :); have qq730 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq30) _ qq361 _ (@HeckeWeil.Money.Bridge.dyadic _ qq21 qq22
     (HeckeWeil.Money.Bridge.right qq21) 1) qq355 qq729 :); have qq731 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq338 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq345 qq348) qq730 :);
     have qq763 := (HeckeWeil.Money.protectCut _ qq762 HeckeWeil.Money.LogConst.lower qq293 qq730 :); have qq764 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq592 2) HeckeWeil.Money.DB.onePos qq763 :); have qq765 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq735 _ qq733) qq741 qq764 :);
     have qq769 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ qq739 _ qq6 (@HeckeWeil.Money.payRight 1733 _ qq62 qq18 qq6 qq55)) qq767 (HeckeWeil.Money.DB.logPosLt _ _ qq768 qq149) :);
     have qq770 := (HeckeWeil.Money.stepTT _ _ _ qq731 (HeckeWeil.Money.stepLT _ _ _ qq765 qq769) :); have qq771 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq315 qq335) qq770 :);
     have qq772 := (HeckeWeil.Money.stepLT _ _ _ qq180 (HeckeWeil.Money.stepTT _ _ _ qq296 qq771) :); (HeckeWeil.Money.crash _ qq772 :)
   exact Classical.byContradiction qq773)

end OAI.NumberTheory.ShaFiniteness.EdgeV
