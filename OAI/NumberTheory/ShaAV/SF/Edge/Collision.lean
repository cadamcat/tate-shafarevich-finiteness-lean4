-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Edge.Interface
import OAI.NumberTheory.ShaAV.SF.Edge.Price
import OAI.NumberTheory.ShaAV.SF.Edge.Packing
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

/- Modified from ShaFiniteness.Edge.Collision; see also credits in ShaFiniteness. -/


namespace OAI.NumberTheory.ShaFiniteness
namespace EdgeV
open OAI.NumberTheory.HeckeWeil.AR Ops

private structure Copy {u : ParamV} (p p' : PacketV u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

private lemma copy {u : ParamV} (p p' : PacketV u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : ParamV} {p p' : PacketV u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u.base g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [PacketV.tag, h.m, h.b])

private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u.base g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, PacketV.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketV u) (q : V → Key u)

private lemma invariant (p' : PacketV u) (e : Dir u) : T.digitV q p e = T.digitV q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u.base g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u.base g p.full.balanced p'.full.balanced
      (by simp [PacketV.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

private lemma collide :
    ∃ e : Dir u, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := PacketV.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : Edge.starV T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Edge.StarsV T u.big u.Γ (Vertex u) := {
    code := c
    x := x
    center _ _ := cell_center ..
    gaussian v := cell_law s.meter p (q v) s.normalized
    diff v := cell_diff s.meter p (q v) s.normalized
    radius i := by rw [ray]; exact radius T p q i
    bits j := (fam j).bits
    disj := fun _ _ hij => Finset.disjoint_coe.mpr (disj hij)
    copy := g
    ch j v k := (copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  haveI := Thermal.packing.{1}
  have hg : u.g ≤ u.P := by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 : ℝ := Nat.cast (Param.r u.base)
                             let qq3 := Real.log qq2
                             let qq4 := Real.log qq3
                             let qq5 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 qq4
                             let qq6 := HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 (Real.log 1) + qq5
                             let qq7 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6
                             have qq8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (Real.log (ParamV.P u))) _ (HeckeWeil.Money.payLeaf 0 173300 qq3)
                             have qq9 := HeckeWeil.Money.payRight _ _ _
                               (HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1) _ qq8
                             let qq10 : ℝ := Nat.cast (ParamV.steps u)
                             let qq11 := qq3 * qq10
                             let qq12 := Real.log qq11
                             let qq13 := HeckeWeil.Money.scale 1733 qq12 + HeckeWeil.Money.scale 1733 (Real.log qq10)
                             let qq14 := HeckeWeil.Money.scale 1733 (Real.log (qq2 ^ 100))
                             let qq15 := qq14 + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 (Real.log
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                             let qq16 := qq13 + qq15
                             let qq17 : ℝ := Nat.cast u.base.t
                             let qq18 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq17
                             let qq19 := Real.log qq18
                             let qq20 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323067 qq19
                             let qq21 := Real.log qq17
                             let qq22 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323067 qq21
                             let qq23 := qq20 + qq22
                             let qq24 := qq17 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                             let qq25 := Real.log qq24
                             let qq26 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532306700000000 qq25
                             let qq27 := qq23 + (qq26 + HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                             let qq28 := qq16 + qq27
                             have qq29 := HeckeWeil.Money.payLeft _ _ _ qq28 _ (HeckeWeil.Money.payLeft _ _ _ qq7 _ qq9)
                             let qq30 := HeckeWeil.Money.scale 0 qq3 + HeckeWeil.Money.scale 1733 (Real.log (ParamV.P u))
                             let qq31 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq30 + qq7
                             let qq32 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + (HeckeWeil.Money.scale 173300 qq3 + HeckeWeil.Money.scale 1733
                               (Real.log (ParamV.P u))) + qq7
                             have qq33 := HeckeWeil.Money.payScale 1733 100 (qq31 + qq28) (qq32 + qq28) qq3 qq29
                             have qq34 := HeckeWeil.Money.payLeft _ _ _ qq27 _ (@HeckeWeil.Money.payRight 1733 qq15 _ qq13 _ (@HeckeWeil.Money.payLeft 1733 qq14 _ _ _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
                             have qq35 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq2 100)
                             have qq36 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq33 (HeckeWeil.Money.payRight _ _ _ qq31 _ qq34) qq35
                             let qq37 := HeckeWeil.Money.scale 3466 (Real.log (qq2 ^ 100))
                             let qq38 := qq37 + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 (Real.log
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                             let qq39 := qq13 + qq38
                             let qq40 := qq39 + qq27
                             have qq41 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                             have qq42 := HeckeWeil.Money.payLeft _ _ _ qq7 _ (HeckeWeil.Money.payLeft _ _ _ qq30 _ qq41)
                             let qq43 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + qq30
                             let qq44 := qq43 + qq7
                             let qq45 := qq44 + qq40
                             have qq46 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532306699998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq45
                               (qq31 + qq40) 1 (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq42)
                             have qq47 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532306699998267 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                             have qq48 := HeckeWeil.Money.payLeft _ _ _
                               (HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq47
                             have qq49 := HeckeWeil.Money.payRight _ _ _ qq43 _ (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq48)
                             have qq50 := HeckeWeil.Money.payScale 5897093418739863571820281946792543104532306699998267 1 qq45 (qq43 + (HeckeWeil.Money.scale 11794186837479727143640563893585086209064613399996534
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6) + qq40) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                               (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq49)
                             have qq51 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq46 qq50 (@HeckeWeil.Money.flipEq _ _
                               (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                             have qq52 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532306699998267 5897093418739863571820281946792543104532306699998267 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                             have qq53 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payRight _ _ _ qq26 _ qq52)
                             have qq54 := HeckeWeil.Money.payRight _ _ _ qq44 _ (HeckeWeil.Money.payRight _ _ _ qq39 _ qq53)
                             have qq55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq40 _ qq49) qq54 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                             have qq56 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 58970934187398635718202819467925431045323067
                               (Real.log 1)
                             have qq57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq56)
                             let qq58 := qq39 + (qq23 + (qq26 + HeckeWeil.Money.scale 11794186837479727143640563893585086209064613399996534 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                             have qq59 := HeckeWeil.Money.payLeft _ _ _ qq58 _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq57)
                             have qq60 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 58970934187398635718202819467925431045323067 _) qq59 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                             have qq61 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq36 qq51) (HeckeWeil.Money.stepLL _ _ _ qq55 qq60)
                             have qq62 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532306700000000 qq25
                             have qq63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11794186837479727143640563893585086209064613399996534 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq62
                             have qq64 := HeckeWeil.Money.payRight _ _ _ qq39 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq63)
                             let qq65 := qq43 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667
                               (Real.log 1) + qq5))
                             let qq66 := HeckeWeil.Money.scale 0 qq25 + HeckeWeil.Money.scale 11794186837479727143640563893585086209064613399996534 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                             let qq67 := qq23 + qq66
                             let qq68 := qq65 + (qq39 + qq67)
                             have qq69 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045323067 100000000 qq68 (qq65 + qq58) qq25 (HeckeWeil.Money.payRight _ _ _ qq65 _ qq64)
                             have qq70 := HeckeWeil.Money.payRight _ _ _ qq39 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq23 _ qq66 qq21
                               (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045323067 qq22 _ qq20 qq21
                               (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045323067 58970934187398635718202819467925431045323067 qq21)))
                             let qq71 := qq20 + HeckeWeil.Money.scale 117941868374797271436405638935850862090646134 qq21 + qq66
                             have qq72 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045323067 1 qq68 (qq65 + (qq39 + qq71)) qq21 (HeckeWeil.Money.payRight _ _ _ qq65 _ qq70)
                             have qq73 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq17)
                             have qq74 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 qq73)
                             have qq75 := HeckeWeil.Money.payLeft _ _ _ qq71 _ (@HeckeWeil.Money.payLeft 1733 _ qq13 qq38 qq12 (@HeckeWeil.Money.payLeft 1733 _ _ _ qq12 (@HeckeWeil.Money.payLeaf 0 1733 qq12)))
                             have qq76 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 1733 qq4
                             have qq77 := HeckeWeil.Money.payRight _ _ _
                               (HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1)) _ qq76
                             have qq78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq77
                             let qq79 := HeckeWeil.Money.scale 0 qq12
                             have qq80 := HeckeWeil.Money.payLeft _ _ _ (qq79 + HeckeWeil.Money.scale 1733 (Real.log qq10) + qq38 + qq71) _ (HeckeWeil.Money.payRight _ _ _ qq43 _ qq78)
                             have qq81 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log qq10)
                             have qq82 := HeckeWeil.Money.payLeft _ _ _ qq38 _ (HeckeWeil.Money.payRight _ _ _ qq79 _ qq81)
                             let qq83 := HeckeWeil.Money.scale 58970934187398635718202819467925431045326533 qq4
                             let qq84 := HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 (Real.log 1) + qq83
                             let qq85 := qq43 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq84)
                             have qq86 := HeckeWeil.Money.payRight _ _ _ qq85 _ (HeckeWeil.Money.payLeft _ _ _ qq71 _ qq82)
                             have qq87 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                               (@HeckeWeil.Money.NormLemma.co₂ _ qq2 qq2 _ _ (@HeckeWeil.Money.NormLemma.rr qq2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq2 99))
                             have qq88 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq87 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                             have qq89 := HeckeWeil.Money.Translate.yes _ _ qq88 (@And.left _ _ (@ParamV.P_bounds u))
                             have qq90 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq2 50) qq89
                             have qq92 := HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_eq _ _ _ qq11 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq10 qq3))
                               (@ParamV.g_eq u))
                             let qq96 := qq79 + HeckeWeil.Money.scale 3466 (Real.log qq10)
                             have qq97 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533 58970934187398635718202819467925431045323067
                               (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                             have qq98 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq97)
                             have qq99 := HeckeWeil.Money.payRight _ _ _ qq85 _ (HeckeWeil.Money.payLeft _ _ _ qq67 _ qq98)
                             have qq100 := HeckeWeil.Money.payRight _ _ _ (qq96 + qq38) _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq23 _ qq66 qq21
                               (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045323067 qq22 _ qq20 qq21
                               (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045323067 58970934187398635718202819467925431045323067 qq21)))
                             have qq101 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq99 (HeckeWeil.Money.payRight _ _ _ qq85 _ qq100)
                             let qq102 := qq96 + (qq37 + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533
                               (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                             have qq103 := HeckeWeil.Money.payRight _ _ _ qq102 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq23 _ qq66 qq19
                               (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq20 _ qq22 qq19
                               (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045323067 58970934187398635718202819467925431045323067 qq19)))
                             let qq105 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq17)
                             have qq109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq18) _ (HeckeWeil.Money.payLeaf 0 1 qq105)
                             have qq110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq109
                             have qq111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq105) _ (HeckeWeil.Money.payLeaf 1 1 qq18)
                             have qq112 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq111
                             have qq118 := fun (qq104 : qq105 = qq18) (qq106 : 0 < qq3) (qq107 : qq3 ≤ qq105) => have qq113 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq110 qq112 (HeckeWeil.Money.weakenEq _ _ qq104) :);
                               have qq114 := (HeckeWeil.Money.stepLT _ _ _ qq113 (@HeckeWeil.Money.payLt 0 _ _ _ _ qq3 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq106) :);
                               have qq117 := (fun (qq108 : qq18 ≤ 0) => have qq115 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq18 _ (@HeckeWeil.Money.payRight 1 _ _ _ qq18 qq111) (@HeckeWeil.Money.payZero 1 _) qq108)
                               (@HeckeWeil.Money.payLe 1 _ _ _ qq3 qq105 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq110 qq107) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ qq114 qq115) :) :);
                               (HeckeWeil.Money.refuteLe _ _ qq117 :)
                             have qq119 := HeckeWeil.Money.NormLemma.ticomm qq17 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq120 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have qq126 := fun (qq121 : 0 < qq11) (qq122 : 0 ≤ qq10) => have qq125 := (fun (qq123 : qq3 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq123 qq122) qq121 :);
                               (HeckeWeil.Money.refuteLe _ _ qq125 :)
                             have qq127 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr qq10)
                             have qq129 := HeckeWeil.Money.DB.rpPos _ qq17 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have qq130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                               (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq17 qq17 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq17)))
                             have qq131 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq130
                             have qq132 := HeckeWeil.Money.Translate.yes _ _ qq131 (Param.r_eq u.base)
                             have qq133 := HeckeWeil.Money.stepTL _ _ _ qq129 (HeckeWeil.Money.flipEq _ _ qq132)
                             have qq134 := HeckeWeil.Money.DB.logPosLe _ _ qq133 (HeckeWeil.Money.weakenEq _ _ qq132)
                             have qq138 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863997499999975000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864000000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq138
                             have qq140 := HeckeWeil.Money.payRight _ _ _ qq43 _ (HeckeWeil.Money.payLeft _ _ _ qq84 _ qq139)
                             let qq141 := HeckeWeil.Money.scale 117941868374797271436405638935850862090646134 qq19 + qq22 + qq66
                             let qq142 := qq102 + qq141
                             let qq143 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) + qq84
                             let qq144 := qq43 + qq143 + qq142
                             have qq145 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399749999997500000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 10000 qq144
                               (qq85 + qq142) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq140)
                             have qq146 := HeckeWeil.Money.payLeft _ _ _ qq142 _
                               (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 qq43 _ qq143 _
                               (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _ _ qq30 _
                               (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 _)))
                             let qq147 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq30 + qq143
                             have qq148 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399749999997500000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400 6932 qq144
                               (qq147 + qq142) 1 qq146
                             have qq149 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq145 qq148 HeckeWeil.Money.LogConst.upper
                             have qq151 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log (qq2 ^ 100) :)
                             have qq152 := HeckeWeil.Money.payLeft _ _ _
                               (HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533 (Real.log (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq151
                             have qq153 := HeckeWeil.Money.payLeft _ _ _ qq141 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq152)
                             have qq154 := HeckeWeil.Money.payLeaf 1733 1733 (Real.log (ParamV.P u))
                             have qq155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq3) _ qq154
                             have qq156 := HeckeWeil.Money.payRight _ _ _
                               (HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1) _ qq155
                             have qq157 := HeckeWeil.Money.payLeft _ _ _
                               (qq96 + (qq14 + HeckeWeil.Money.scale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533 (Real.log
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq141) _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq156)
                             have qq158 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq133) qq89
                             have qq159 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq147 _ qq153) qq157 qq158
                             have qq160 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533 (Real.log
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                             have qq161 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payRight _ _ _ qq14 _ qq160)
                             let qq162 := HeckeWeil.Money.scale 0 qq3 + HeckeWeil.Money.scale 3466 (Real.log (ParamV.P u))
                             let qq163 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000117941868374797271436405638935850862090649600 1 + qq162
                             have qq164 := HeckeWeil.Money.payRight _ _ _ (qq163 + qq143) _ (HeckeWeil.Money.payLeft _ _ _ qq141 _ qq161)
                             have qq165 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992595761949930607879654085579431412310107748667 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992477820081555810608217679940495561448017102533
                               (Real.log 1)
                             have qq166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                               (HeckeWeil.Money.payLeft _ _ _ qq83 _ qq165)
                             let qq167 := qq96 + (qq14 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                             have qq168 := HeckeWeil.Money.payLeft _ _ _ (qq167 + qq141) _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq166)
                             have qq169 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq175 := fun (qq170 : 0 < qq18) (qq171 : 0 ≤ qq17) => have qq174 := (fun (qq172 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                               (HeckeWeil.Money.DB.mulBN _ _ qq172 qq171) qq170 :); (HeckeWeil.Money.refuteLe _ _ qq174 :)
                             have qq184 := fun (qq176 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq177 : HeckeWeil.Money.scale 10000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq176 :);
                               have qq180 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                               (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) qq177 :); have qq183 := (fun (qq178 : 1 ≤ Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) => have qq181 := (HeckeWeil.Money.stepTL _ _ _ qq180 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) qq178) :); (HeckeWeil.Money.crash _
                               (HeckeWeil.Money.stepTT _ _ _ qq179 qq181) :) :); (HeckeWeil.Money.refuteLe _ _ qq183 :)
                             have qq185 := HeckeWeil.Money.protectCut _ qq184 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                             have qq188 := HeckeWeil.Money.payRight _ _ _ qq167 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq23 _ qq66 qq19
                               (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045323067 qq20 _ qq22 qq19
                               (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045323067 58970934187398635718202819467925431045323067 qq19)))
                             have qq189 := HeckeWeil.Money.payRight _ _ _ (qq163 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 170141183460469231731687303715884105727994999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124851200
                               (Real.log 1) + qq83))) _ qq188
                             have qq190 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045326533 58970934187398635718202819467925431045323067 qq4
                             have qq191 := HeckeWeil.Money.payRight _ _ _
                               (HeckeWeil.Money.scale 170141183460469231731687303715884105727994999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124851200 (Real.log 1)) _ qq190
                             have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq191
                             have qq193 := HeckeWeil.Money.payLeft _ _ _ (qq167 + qq67) _ (HeckeWeil.Money.payRight _ _ _ qq163 _ qq192)
                             have qq197 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq105) _ (HeckeWeil.Money.payLeaf 0 1 qq18)
                             have qq198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq197
                             have qq199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq18) _ (HeckeWeil.Money.payLeaf 1 1 qq105)
                             have qq200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq3) _ qq199
                             have qq205 := fun (qq194 : qq105 = qq18) (qq195 : qq105 ≤ qq3) => have qq201 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq198 qq200 (HeckeWeil.Money.flipEq _ _ qq194) :); have qq204 := (fun (qq196 : qq3 < qq18) =>
                               have qq202 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq105 qq3 qq200 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq195)
                               (@HeckeWeil.Money.payLt 0 _ _ _ qq3 qq18 (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payLeaf 1 1 qq3)) qq198 qq196) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq201 qq202) :) :);
                               (HeckeWeil.Money.refuteLt _ _ qq204 :)
                             have qq206 := HeckeWeil.Money.DB.logPosLe _ _ qq129 (HeckeWeil.Money.flipEq _ _ qq132)
                             have qq207 := HeckeWeil.Money.protectCut _ qq205 (HeckeWeil.Money.DB.rpLog _ _ _ qq119 qq120) qq206
                             let qq210 := HeckeWeil.Money.scale 170141183460469231731687303715884105727994999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124851200
                               (Real.log 1) + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 qq4
                             let qq211 := qq163 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) + qq210)
                             have qq212 := HeckeWeil.Money.payRight _ _ _ qq211 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532306699998267 _ qq67 qq167 _
                               (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532306699998267 _ qq66 qq23 _ (@HeckeWeil.Money.payRight 5897093418739863571820281946792543104532306699998267 _ _ _ _ qq52)))
                             have qq213 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532306699998267 qq25
                             have qq214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq213
                             have qq215 := HeckeWeil.Money.payRight _ _ _ qq167 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq214)
                             let qq217 : ℝ := Nat.cast u.Y
                             have qq220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq24 + HeckeWeil.Money.scale 1 (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 1 qq217)
                             have qq221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 1 1 qq24)
                             have qq222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq217) _ qq221
                             have qq228 := fun (qq216 : qq217 ≤ qq24) (qq218 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ qq217) =>
                               have qq223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq220 qq222 qq216 :); have qq225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 1 1 _))) qq220 qq218 :); have qq227 := (fun (qq219 : qq24 < Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have qq224 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq222
                               (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) qq219 :); have qq226 := (HeckeWeil.Money.stepLT _ _ _ qq223
                               (HeckeWeil.Money.stepTL _ _ _ qq224 qq225) :); (HeckeWeil.Money.crash _ qq226 :) :); (HeckeWeil.Money.refuteLt _ _ qq227 :)
                             have qq229 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have qq230 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                             have qq231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                             have qq232 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                             have qq233 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                             have qq234 := HeckeWeil.Money.NormLemma.tr _ _ _ qq231 (HeckeWeil.Money.NormLemma.tr _ _ _ qq232 qq233)
                             have qq235 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) qq234
                             have qq236 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq235) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                             have qq237 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq236
                             have qq238 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                             have qq239 := HeckeWeil.Money.NormLemma.tr _ _ _ qq230 (HeckeWeil.Money.NormLemma.tr _ _ _ qq237 qq238)
                             have qq240 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) qq239
                             have qq241 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq17) qq240
                             have qq242 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq217) qq241
                             have qq243 := HeckeWeil.Money.Translate.yes _ _ qq242 (ParamV.y_small u)
                             have qq244 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                             have qq245 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq244
                             have qq246 := HeckeWeil.Money.NormLemma.tr _ _ _ qq245 (@HeckeWeil.Money.NormLemma.ti1' _)
                             have qq247 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq246
                             have qq248 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq247) (HeckeWeil.Money.NormLemma.rr qq217)
                             have qq249 := HeckeWeil.Money.Translate.yes _ _ qq248 (ParamV.y_big u)
                             have qq250 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right qq24) (@Real.exp_pos _) (HeckeWeil.Money.protectCut _ qq228 qq243 qq249)
                             have qq251 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq212 (HeckeWeil.Money.payRight _ _ _ qq211 _ qq215) qq250
                             let qq253 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + qq162
                             have qq254 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 qq4
                             have qq255 := HeckeWeil.Money.payRight _ _ _
                               (HeckeWeil.Money.scale 170141183460469231731687303715884105727994999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124851200 (Real.log 1)) _ qq254
                             have qq256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq255
                             let qq257 := qq23 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267 qq25 + HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                             let qq258 := qq167 + qq257
                             have qq259 := HeckeWeil.Money.payLeft _ _ _ qq258 _ (HeckeWeil.Money.payRight _ _ _ qq253 _ qq256)
                             have qq260 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
                             have qq261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq210) _ (HeckeWeil.Money.payLeft _ _ _ qq162 _ qq260)
                             have qq262 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq259 (HeckeWeil.Money.payLeft _ _ _ qq258 _ qq261)
                             have qq263 := HeckeWeil.Money.payLeaf 0 7548279575987025371929960891894455173801574400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq263
                             have qq265 := HeckeWeil.Money.payRight _ _ _ qq163 _ (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq264)
                             let qq266 := qq211 + qq258
                             have qq267 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 qq266 (qq163 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq210) + qq258) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq258 _ qq265)
                             have qq268 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq262 (HeckeWeil.Money.payNeg _ _ _ _ qq267)
                             let qq269 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 170141183460469231731687303715884105727994999999949999999999999999999999999999999999999999999999999999999985073582031486418487871765519926973758124851200
                               (Real.log 1) + qq5)
                             have qq270 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (qq253 + qq269 + qq258) qq266 (qq4 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) qq268
                             have qq271 := HeckeWeil.Money.payLeft _ _ _ qq258 _ (@HeckeWeil.Money.payLeft 173300 qq253 _ qq269 qq3 (@HeckeWeil.Money.payRight 173300 qq162 _ _ qq3 (@HeckeWeil.Money.payLeft 173300 _ _ _ qq3
                               (HeckeWeil.Money.payLeaf 0 173300 qq3))))
                             let qq273 := HeckeWeil.Money.scale 58970934187398635718202819467925431045323066999982670000000000000000000000000000000000000000000000000000000058970934187398635718202819467925431045324800 1 + (HeckeWeil.Money.scale 173300 qq3 + HeckeWeil.Money.scale 3466
                               (Real.log (ParamV.P u)))
                             have qq274 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600
                               (Real.log 1)
                             have qq275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq5 _ qq274)
                             have qq276 := HeckeWeil.Money.payLeft _ _ _ qq258 _ (HeckeWeil.Money.payRight _ _ _ qq273 _ qq275)
                             have qq277 := HeckeWeil.Money.payLeaf 7548279575987025371929960891894455173801574400 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have qq278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq277
                             have qq279 := HeckeWeil.Money.payRight _ _ _ qq273 _ (HeckeWeil.Money.payLeft _ _ _ qq6 _ qq278)
                             let qq280 := qq273 + qq7
                             have qq281 := HeckeWeil.Money.payScale 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 1
                               (qq273 + (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7548279575987025371929960891894455173801574400
                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq6) + qq258) (qq280 + qq258) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq258 _ qq279)
                             have qq282 := HeckeWeil.Money.payLeft _ _ _ qq257 _
                               (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 _ qq15 qq96 _
                               (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 _ _ qq14 _
                               (@HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863997499999974999999999999999999999999999999999999999999999999999999992536791015743209243935882759963486879062425600 _)))
                             have qq283 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq281 (HeckeWeil.Money.payRight _ _ _ qq280 _ qq282)
                             have qq289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                             have qq293 := fun (qq284 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq285 : HeckeWeil.Money.scale 10000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq287 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq284 :);
                               have qq288 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                               (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) qq285 :); have qq292 := (fun (qq286 : HeckeWeil.Money.scale 2 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have qq290 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 19320000 10000 _))) qq289 qq286 :); have qq291 := (HeckeWeil.Money.stepTT _ _ _ qq287 (HeckeWeil.Money.stepTL _ _ _ qq288 qq290) :); (HeckeWeil.Money.crash _ qq291 :) :);
                               (HeckeWeil.Money.refuteLe _ _ qq292 :)
                             have qq294 := HeckeWeil.Money.protectCut _ qq293 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                             have qq295 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                               (HeckeWeil.Money.Bridge.dyadic _ _ _ qq169 1) HeckeWeil.Money.DB.onePos qq294
                             have qq296 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq276 qq283 qq295
                             have qq297 := HeckeWeil.Money.payLeft _ _ _ (qq96 + qq15 + qq257) _ (@HeckeWeil.Money.payLeft 1733 _ qq273 qq7 _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ qq154)))
                             have qq298 := HeckeWeil.Money.payLeft _ _ _ qq257 _ (@HeckeWeil.Money.payLeft 1733 qq96 _ qq15 qq12 (@HeckeWeil.Money.payLeft 1733 qq79 _ _ qq12 (@HeckeWeil.Money.payLeaf 0 1733 qq12)))
                             have qq299 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq133) qq89
                             have qq303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (ParamV.P u) + HeckeWeil.Money.scale 1 qq11) _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.g u))
                             have qq304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.P u)) _ (HeckeWeil.Money.payLeaf 1 1 qq11)
                             have qq305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (ParamV.g u)) _ qq304
                             have qq307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 qq11) _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u))
                             have qq308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (ParamV.g u)) _ qq307
                             have qq309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ParamV.P u) + HeckeWeil.Money.scale 2 qq11) _ (HeckeWeil.Money.payLeaf 0 1 (ParamV.g u))
                             have qq314 := fun (qq300 : ParamV.g u = qq11) (qq301 : ParamV.P u < ParamV.g u) => have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq303 qq305 (HeckeWeil.Money.weakenEq _ _ qq300) :);
                               have qq310 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq308 qq309 qq301 :); have qq313 := (fun (qq302 : qq11 < ParamV.P u) => have qq311 := (HeckeWeil.Money.stepTT _ _ _ qq310 (@HeckeWeil.Money.payLt 0 _ _ _ qq11 _
                               (@HeckeWeil.Money.payRight 1 _ _ _ qq11 (@HeckeWeil.Money.payRight 1 _ _ _ qq11 (HeckeWeil.Money.payLeaf 1 1 qq11))) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                               (HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)))) qq302) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq306 qq311) :) :); (HeckeWeil.Money.refuteLt _ _ qq313 :)
                             have qq318 := HeckeWeil.Money.payRight _ _ _ qq32 _ (@HeckeWeil.Money.payLeft 1733 qq16 _ qq257 _ (@HeckeWeil.Money.payLeft 1733 qq13 _ qq15 _ (@HeckeWeil.Money.payRight 1733 _ _ _ _ qq81)))
                             have qq319 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532306699998267 1733 qq25
                             have qq320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532306699998267 (Real.log (Real.exp
                               (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq319
                             have qq321 := HeckeWeil.Money.payRight _ _ _ qq16 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq320)
                             have qq322 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr qq10)
                             have qq323 := HeckeWeil.Money.Translate.yes _ _ qq322 (And.left (ParamV.steps_bounds u))
                             have qq324 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos qq323
                             have qq331 := fun (qq325 : qq217 ≤ qq24) (qq326 : qq10 ≤ qq217) => have qq330 := (fun (qq327 : qq24 < qq10) => have qq328 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ qq24 qq10
                               (@HeckeWeil.Money.payRight 1 _ _ _ qq24 (@HeckeWeil.Money.payRight 1 _ _ _ qq24 (HeckeWeil.Money.payLeaf 1 1 qq24))) (@HeckeWeil.Money.payLeft 1 _ _ _ qq10 (@HeckeWeil.Money.payLeaf 1 1 qq10)) qq327)
                               (@HeckeWeil.Money.payLe 1 _ _ _ qq10 qq217 (@HeckeWeil.Money.payLeft 1 _ _ _ qq10 (@HeckeWeil.Money.payLeaf 1 1 qq10)) (@HeckeWeil.Money.payRight 1 _ _ _ qq217 (@HeckeWeil.Money.payLeft 1 _ _ _ qq217
                               (HeckeWeil.Money.payLeaf 0 1 qq217))) qq326) :); have qq329 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq217 qq24 (@HeckeWeil.Money.payRight 1 _ _ _ qq217
                               (@HeckeWeil.Money.payLeft 1 _ _ _ qq217 (HeckeWeil.Money.payLeaf 0 1 qq217))) (@HeckeWeil.Money.payRight 1 _ _ _ qq24 (@HeckeWeil.Money.payRight 1 _ _ _ qq24
                               (HeckeWeil.Money.payLeaf 1 1 qq24))) qq325) qq328 :); (HeckeWeil.Money.crash _ qq329 :) :); (HeckeWeil.Money.refuteLt _ _ qq330 :)
                             have qq332 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq10) (HeckeWeil.Money.NormLemma.rr qq217)
                             have qq333 := HeckeWeil.Money.Translate.yes _ _ qq332 (And.right (ParamV.steps_bounds u))
                             have qq334 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq10) _ _ _ (HeckeWeil.Money.Bridge.right qq24) qq324 (HeckeWeil.Money.protectCut _ qq331 qq243 qq333)
                             have qq335 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq318 (HeckeWeil.Money.payRight _ _ _ qq32 _ qq321) qq334
                             have qq338 := fun (qq1 : ¬ParamV.g u ≤ ParamV.P u) => have qq91 := (HeckeWeil.Money.stepLT _ _ _ qq90 (HeckeWeil.Money.refuteLe _ _ qq1) :); have qq93 := (HeckeWeil.Money.DB.mulLogP _ _
                               (HeckeWeil.Money.stepTL _ _ _ qq91 qq92) :); have qq94 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq65 _ qq75) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq80 qq86)
                               (HeckeWeil.Money.weakenEq _ _ qq93) :); have qq95 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq69 qq72 qq74) qq94 :); have qq128 := (HeckeWeil.Money.protectCut _ qq126
                               (HeckeWeil.Money.stepTL _ _ _ qq91 qq92) qq127 :); have qq135 := (HeckeWeil.Money.protectCut _ qq118 (HeckeWeil.Money.DB.rpLog _ _ _ qq119 qq120) qq128 qq134 :); have qq136 := (HeckeWeil.Money.flipEq _ _
                               (HeckeWeil.Money.DB.mulLogP _ _ qq135) :); have qq137 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq101 (HeckeWeil.Money.payRight _ _ _ qq85 _ qq103) qq136 :); have qq150 := (HeckeWeil.Money.stepLT _ _ _ qq95
                               (HeckeWeil.Money.stepLT _ _ _ qq137 qq149) :); have qq186 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ qq169 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ qq175 qq135 qq73) qq185 :);
                               have qq187 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq164 qq168 qq186 :); have qq208 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq18) _ _ _
                               (HeckeWeil.Money.Bridge.right qq3) qq135 qq207 :); have qq209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq189 qq193 qq208 :); have qq252 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq159 qq187)
                               (HeckeWeil.Money.stepLL _ _ _ qq209 qq251) :); have qq272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq270 qq271 (@HeckeWeil.Money.Bridge.tangent _ qq3 qq4 (HeckeWeil.Money.Bridge.right qq3) 128 qq128) :);
                               have qq315 := (HeckeWeil.Money.protectCut _ qq314 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_eq _ _ _ qq11 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq10 qq3))
                               (@ParamV.g_eq u)) (HeckeWeil.Money.refuteLe _ _ qq1) :); have qq316 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (ParamV.P u)) _ _ _ (HeckeWeil.Money.Bridge.right qq11) qq299 qq315 :);
                               have qq317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq297 (HeckeWeil.Money.payRight _ _ _ qq32 _ qq298) qq316 :); have qq336 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq272 qq296)
                               (HeckeWeil.Money.stepLL _ _ _ qq317 qq335) :); have qq337 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq61 qq150) (HeckeWeil.Money.stepTT _ _ _ qq252 qq336) :);
                               (HeckeWeil.Money.crash _ qq337 :)
                             exact Classical.byContradiction qq338)
  obtain ⟨i,j,hij,h⟩ := D.collision hg log_card
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end EdgeV

/-- Edge collision in tensor models. -/
public instance edgeCollisionV : EdgeCollisionV where
  digit_eq T _ q p := EdgeV.invariant T p q
  collision T _ q p := EdgeV.collide T p q

end OAI.NumberTheory.ShaFiniteness
