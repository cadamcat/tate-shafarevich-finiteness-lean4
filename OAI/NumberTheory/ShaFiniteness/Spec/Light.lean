-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Spec.Term
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Paying for involvement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
open scoped BigOperators

variable {E : Geo} {u : Param} {K L : Amb}
  [NumberField K] [IsGalois ℚ K] [NumberField L]
  {B : Arena E u K} {q : Nat.Primes}

attribute [local instance] pads

lemma sum_diffLog_le (s : Finset Nat.Primes) :
    ∑ q ∈ s, diffLog L q ≤ rdLog L := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_unram L)
  rw [rdLog_sum (s ∪ t) (fun q h => ht q (fun hq => h (Finset.mem_union_right _ hq)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => diffLog_nonneg ..)

/-- A varying term pays, since its own local different is nonzero. -/
lemma Term.Over.pay {t : Term E} (h : t.Over L) (r : Ready B L) (hq : B.Hot q)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    diffLog K q ≤ u.P ^ 111 * localDiff L e := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3
   have qq1 := @movement _ _ _ _ _ qqi1 h (@Ready.le _ _ _ qqi1 qqi2 _ _ qqi3 r) _ _ _ hi hne
   have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq12 := log (Nat.cast q.val)
   let qq13 := localDiff L e
   let qq14 : ℝ := Nat.cast u.t
   let qq15 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq14
   let qq16 := HeckeWeil.Money.scale 200000 qq15
   let qq17 := qq16 + HeckeWeil.Money.scale 68056473384187692692674921486353642291204000 (log 1)
   let qq18 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994690000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq17
   let qq19 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq18
   let qq20 : ℝ := Nat.cast (Param.r u)
   let qq21 := qq20 ^ 100
   let qq22 := qq21 ^ 111
   let qq23 := log qq22
   let qq24 := HeckeWeil.Money.scale 2000 qq23
   let qq25 := log (qq13 * qq22)
   let qq26 := log qq13
   let qq27 := HeckeWeil.Money.scale 2000 qq25 + HeckeWeil.Money.scale 2000 qq26
   let qq28 := qq24 + qq27
   let qq29 := log qq20
   let qq30 := log qq21
   have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222000 qq30) _ (HeckeWeil.Money.payLeaf 0 200000 qq29)
   have qq32 := HeckeWeil.Money.payRight _ _ _ qq19 _ (HeckeWeil.Money.payLeft _ _ _ qq28 _ qq31)
   let qq33 := log qq12
   let qq34 := qq21 ^ 110
   let qq35 := qq12 + qq34
   let qq36 := HeckeWeil.Money.NormLemma.qp 1 0 * qq35
   let qq37 := log qq36
   let qq38 := HeckeWeil.Money.scale 2000 qq37
   let qq39 := log qq35
   let qq40 := HeckeWeil.Money.NormLemma.qp 0 1 * qq12
   let qq41 := log qq40
   let qq42 := HeckeWeil.Money.scale 2000 qq41
   let qq43 := HeckeWeil.Money.scale 2000 qq39 + qq42
   let qq44 := qq38 + qq43
   let qq45 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq14)
   let qq46 := HeckeWeil.Money.scale 200000 qq45
   let qq47 := qq46 + HeckeWeil.Money.scale 68056473384187692692674921486353642291202000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq48 := HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + qq47
   let qq49 := log qq15
   let qq50 := HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 qq49
   let qq51 := log qq14
   let qq52 := HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 qq51
   let qq53 := qq52 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq54 := qq50 + qq53
   let qq55 := qq48 + qq54
   let qq56 := HeckeWeil.Money.scale 2000 qq33 + HeckeWeil.Money.scale 2000 (log qq34) + qq44 + qq55
   let qq57 := HeckeWeil.Money.scale 0 qq29
   let qq58 := HeckeWeil.Money.scale 222000 qq30 + qq57
   let qq59 := HeckeWeil.Money.scale 222000 qq30 + HeckeWeil.Money.scale 200000 qq29
   let qq60 := qq59 + qq28
   let qq61 := qq19 + qq60
   have qq62 := HeckeWeil.Money.payScale 2000 100 (qq19 + (qq58 + qq28) + qq56) (qq61 + qq56) qq29 (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq32)
   have qq63 := HeckeWeil.Money.payRight _ _ _ qq19 _ (@HeckeWeil.Money.payLeft 2000 qq58 _ qq28 qq30 (@HeckeWeil.Money.payLeft 2000 _ _ qq57 qq30 (@HeckeWeil.Money.payLeaf 222000 2000 qq30)))
   have qq64 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq20 100)
   have qq65 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq62 (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq63) qq64
   have qq66 := HeckeWeil.Money.payRight _ _ _ qq19 _ (@HeckeWeil.Money.payLeft 222000 _ _ qq28 qq30 (@HeckeWeil.Money.payLeft 222000 _ _ qq57 qq30 (@HeckeWeil.Money.payLeaf 2000 222000 qq30)))
   let qq67 := HeckeWeil.Money.scale 2000 qq30 + qq57
   have qq68 := HeckeWeil.Money.payScale 2000 111 (qq19 + (qq67 + qq28) + qq56) (qq19 + (HeckeWeil.Money.scale 224000 qq30 + qq57 + qq28) + qq56) qq30 (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq66)
   have qq69 := HeckeWeil.Money.payRight _ _ _ qq19 _ (@HeckeWeil.Money.payRight 2000 qq28 _ qq67 qq23 (@HeckeWeil.Money.payLeft 2000 qq24 _ qq27 qq23 (@HeckeWeil.Money.payLeaf 2000 2000 qq23)))
   have qq70 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq21 111)
   have qq71 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq68 (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq69) qq70
   have qq72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 qq33) _ (HeckeWeil.Money.payLeaf 0 2000 (log qq34))
   have qq73 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (HeckeWeil.Money.payLeft _ _ _ qq44 _ qq72)
   let qq74 := HeckeWeil.Money.scale 4000 qq23 + qq27
   let qq75 := qq19 + (qq67 + qq74)
   have qq76 := HeckeWeil.Money.payLeft _ _ _ qq74 _ (@HeckeWeil.Money.payLeft 220000 _ _ qq57 qq30 (@HeckeWeil.Money.payLeaf 2000 220000 qq30))
   let qq77 := HeckeWeil.Money.scale 0 (log qq34)
   let qq78 := HeckeWeil.Money.scale 2000 qq33 + qq77
   let qq79 := qq78 + qq44
   let qq80 := qq79 + qq55
   have qq81 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payRight _ _ _ qq19 _ qq76)
   let qq82 := qq58 + qq74
   let qq83 := qq19 + qq82 + qq80
   have qq84 := HeckeWeil.Money.payScale 2000 110 (qq75 + qq80) qq83 qq30 qq81
   have qq85 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq21 110)
   have qq86 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq75 _ qq73) qq84 qq85
   have qq87 := HeckeWeil.Money.payLeaf 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 680564733841876926926749214863536422912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq87
   have qq89 := HeckeWeil.Money.payLeft _ _ _ qq82 _ (HeckeWeil.Money.payLeft _ _ _ qq18 _ qq88)
   let qq90 := HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq18 + qq82
   let qq91 := qq90 + qq80
   have qq92 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291200000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq91 qq83 1
     (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq89)
   have qq93 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1) _ qq93
   have qq95 := HeckeWeil.Money.payLeft _ _ _ qq82 _ (HeckeWeil.Money.payLeft _ _ _ qq18 _ qq94)
   have qq96 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291200000 1 qq91
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 136112946768375385385349842972707284582400000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq18 + qq82 + qq80)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq95)
   have qq97 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 qq96 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq98 := HeckeWeil.Money.payRight _ _ _ qq48 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 qq53 _ qq50 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 _ _ qq52 _
     (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 68056473384187692692674921486353642291200000 _)))
   have qq99 := HeckeWeil.Money.payRight _ _ _ qq90 _ (HeckeWeil.Money.payRight _ _ _ qq79 _ qq98)
   have qq100 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq95) qq99 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have qq101 := HeckeWeil.Money.stepLL _ _ _ qq86 (HeckeWeil.Money.stepLL _ _ _ qq97 qq100)
   have qq102 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq65 qq71) qq101
   have qq103 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291204000 68056473384187692692674921486353642291204000 (log 1)
   have qq104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994690000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq16 _ qq103)
   have qq105 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq104
   let qq106 := qq50 + (qq52 + HeckeWeil.Money.scale 136112946768375385385349842972707284582400000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq107 := qq79 + (qq48 + qq106)
   have qq108 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq105)
   have qq109 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 68056473384187692692674921486353642291204000 _) qq108 (HeckeWeil.Money.flipEq _ _ log_one)
   have qq110 := HeckeWeil.Money.payLeaf 136112946768375385385349842972707284582406000 2000 (log 1)
   have qq111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994692000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq16 _ qq110)
   have qq112 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq111
   have qq113 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq112)
   have qq114 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994690000 2000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq115 := HeckeWeil.Money.payLeft _ _ _ (qq16 + HeckeWeil.Money.scale 136112946768375385385349842972707284582408000 (log 1)) _ qq114
   have qq116 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq115
   have qq117 := HeckeWeil.Money.payLeft _ _ _ qq107 _ (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq116)
   have qq118 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq113 (HeckeWeil.Money.payNeg _ _ _ _ qq117)
   have qq119 := HeckeWeil.Money.payRight _ _ _ qq79 _ (@HeckeWeil.Money.payLeft 2000 qq48 _ qq106 _ (@HeckeWeil.Money.payLeft 2000 _ _ qq47 _ (@HeckeWeil.Money.payLeaf 2000 2000 _)))
   have qq120 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994692000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq16 + HeckeWeil.Money.scale 136112946768375385385349842972707284582406000 (log 1))) + qq82) _ qq119
   have qq121 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq118 qq120 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
   have qq122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 136112946768375385385349842972707284582406000 (log 1)) _ (HeckeWeil.Money.payLeaf 0 200000 qq15)
   have qq123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994692000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq122
   have qq124 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq123
   have qq125 := HeckeWeil.Money.payLeft _ _ _ (qq79 + (HeckeWeil.Money.scale 4000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + qq47 + qq106)) _ (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq124)
   have qq126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291202000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 200000 200000 qq45)
   have qq127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ qq126
   have qq128 := HeckeWeil.Money.payRight _ _ _ qq79 _ (HeckeWeil.Money.payLeft _ _ _ qq106 _ qq127)
   let qq129 := HeckeWeil.Money.scale 0 qq15
   let qq130 := qq129 + HeckeWeil.Money.scale 136112946768375385385349842972707284582406000 (log 1)
   let qq131 := HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994692000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq130) + qq82
   have qq132 := HeckeWeil.Money.NormLemma.ticomm qq14 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq133 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq134 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq132 qq133)
   have qq135 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq125 (HeckeWeil.Money.payRight _ _ _ qq131 _ qq128) qq134
   have qq136 := HeckeWeil.Money.stepLL _ _ _ qq109 (HeckeWeil.Money.stepLL _ _ _ qq121 qq135)
   let qq137 := HeckeWeil.Money.scale 400000 qq45
   let qq138 := qq137 + HeckeWeil.Money.scale 68056473384187692692674921486353642291202000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq139 := HeckeWeil.Money.scale 4000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + qq138 + qq106
   have qq140 := HeckeWeil.Money.payLeft _ _ _ qq139 _ (@HeckeWeil.Money.payRight 2000 _ qq44 qq78 qq37 (@HeckeWeil.Money.payLeft 2000 _ qq38 qq43 qq37 (@HeckeWeil.Money.payLeaf 0 2000 qq37)))
   have qq141 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994692000 2000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq142 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq141)
   let qq143 := HeckeWeil.Money.scale 0 qq37
   have qq144 := HeckeWeil.Money.payLeft _ _ _ (qq78 + (qq143 + qq43) + qq139) _ (HeckeWeil.Money.payLeft _ _ _ qq82 _ qq142)
   have qq145 := HeckeWeil.Money.payRight _ _ _ qq78 _ (@HeckeWeil.Money.payRight 2000 qq43 _ qq143 qq39 (@HeckeWeil.Money.payLeft 2000 _ _ qq42 qq39 (@HeckeWeil.Money.payLeaf 2000 2000 qq39)))
   let qq146 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994694000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq130
   let qq147 := HeckeWeil.Money.scale 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq146
   let qq148 := qq147 + qq82
   have qq149 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payLeft _ _ _ qq139 _ qq145)
   let qq157 := HeckeWeil.Money.scale 10000 qq35
   let qq158 := HeckeWeil.Money.scale 5000 qq36 + HeckeWeil.Money.scale 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let qq159 := qq157 + qq158
   have qq160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq34) _ (HeckeWeil.Money.payLeaf 0 10000 qq12)
   have qq161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ qq160
   have qq162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 qq12) _ (HeckeWeil.Money.payLeaf 0 10000 qq34)
   have qq163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1) _ qq162
   have qq164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq161) (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq163)
   let qq166 := HeckeWeil.Money.scale 0 qq12
   let qq167 := qq166 + HeckeWeil.Money.scale 0 qq34
   let qq168 := HeckeWeil.Money.scale 48045692 1 + qq167
   let qq169 := qq168 + qq159
   have qq170 := HeckeWeil.Money.payScale 5000 2 qq169 (qq168 + (HeckeWeil.Money.scale 20000 qq35 + qq158)) qq35 (@HeckeWeil.Money.payRight 10000 qq159 _ _ qq35 (@HeckeWeil.Money.payLeft 10000 qq157 _ qq158 qq35
     (@HeckeWeil.Money.payLeaf 10000 10000 qq35)))
   have qq171 := HeckeWeil.Money.payRight _ _ _ qq168 _ (@HeckeWeil.Money.payRight 5000 qq158 _ qq157 qq36 (@HeckeWeil.Money.payLeft 5000 _ _ _ qq36 (@HeckeWeil.Money.payLeaf 5000 5000 qq36)))
   let qq172 := HeckeWeil.Money.scale 10000 qq36
   let qq173 := qq157 + (qq172 + HeckeWeil.Money.scale 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq174 := qq168 + qq173
   have qq175 := HeckeWeil.Money.payScale 5000 1 qq169 qq174 qq36 qq171
   let qq177 := HeckeWeil.Money.scale 0 1 + qq167
   let qq178 := qq177 + qq173
   have qq179 := HeckeWeil.Money.payScale 6932 6931 qq178 qq174 1 (@HeckeWeil.Money.payLeft 48045692 _ qq168 qq173 _ (@HeckeWeil.Money.payLeft 48045692 _ _ qq167 _ (@HeckeWeil.Money.payLeaf 0 48045692 _)))
   have qq180 := HeckeWeil.Money.payLeaf 69320000 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq181 := HeckeWeil.Money.payRight _ _ _ qq157 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq180)
   let qq182 := qq177 + (qq157 + (qq172 + HeckeWeil.Money.scale 138640000 (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq183 := HeckeWeil.Money.payScale 6932 10000 qq178 qq182 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payRight _ _ _ qq177 _ qq181)
   have qq186 := HeckeWeil.Money.payLeaf 69330000 69310000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq187 := HeckeWeil.Money.payRight _ _ _ qq157 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq186)
   let qq188 := qq157 + (qq172 + HeckeWeil.Money.scale 69330000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq189 := qq177 + qq188
   have qq190 := HeckeWeil.Money.payScale 6931 10000 qq189 qq182 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payRight _ _ _ qq177 _ qq187)
   have qq191 := HeckeWeil.Money.payLeft _ _ _ qq167 _ (HeckeWeil.Money.payLeaf 0 48045692 1)
   have qq192 := HeckeWeil.Money.payScale 6931 6932 qq189 (qq168 + qq188) 1 (HeckeWeil.Money.payLeft _ _ _ qq188 _ qq191)
   have qq194 := HeckeWeil.Money.payLeaf 69320000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq195 := HeckeWeil.Money.payRight _ _ _ qq157 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq194)
   have qq197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + (HeckeWeil.Money.scale 10000 qq12 + HeckeWeil.Money.scale 10000 qq34)) _ (@HeckeWeil.Money.payRight 5000 qq158 _ qq157 qq36
     (@HeckeWeil.Money.payLeft 5000 _ qq172 _ qq36 (@HeckeWeil.Money.payLeaf 5000 5000 qq36)))
   have qq203 := fun (qq150 : qq35 = qq35) (qq151 : HeckeWeil.Money.scale 1 qq36 = HeckeWeil.Money.scale 2 qq35) (qq152 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq153 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq154 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ qq12) (qq155 : 0 < qq34) =>
     have qq165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq164 (@HeckeWeil.Money.payRight 10000 qq159 _ _ qq35 (@HeckeWeil.Money.payLeft 10000 qq157 _ qq158 qq35 (@HeckeWeil.Money.payLeaf 10000 10000 qq35)))
     (HeckeWeil.Money.flipEq _ _ qq150) :); have qq176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170 qq175 (@HeckeWeil.Money.flipEq _ _ qq151) :); have qq184 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq179 qq183 qq152 :);
     have qq185 := (HeckeWeil.Money.stepLT _ _ _ qq165 (HeckeWeil.Money.stepLT _ _ _ qq176 qq184) :); have qq193 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq190 qq192 qq153 :); have qq196 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq168 _ qq195) (@HeckeWeil.Money.payLeft 10000 qq168 _ qq173 qq12 qq161) qq154 :); have qq202 := (fun (qq156 : qq36 ≤ 0) => have qq198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq197
     (@HeckeWeil.Money.payZero 5000 _) qq156 :); have qq199 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 9999 _ _ _ _ qq34 (@HeckeWeil.Money.payZero 10000 _) (@HeckeWeil.Money.payLeft 10000 _ _ qq173 qq34 qq163) qq155) qq198 :);
     have qq200 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq193 qq196) qq199 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq185 qq200) :) :); (HeckeWeil.Money.refuteLe _ _ qq202 :)
   have qq204 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast q.val))
   have qq205 := Nat.Prime.two_le (@Subtype.property ℕ (fun p => Nat.Prime p) q)
   have qq206 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) (HeckeWeil.Money.Translate.yes _ _ qq204 qq205)
   have qq207 := HeckeWeil.Money.DB.rpPos _ qq14 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have qq208 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq14)
   have qq209 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq208
   have qq210 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq209
   have qq211 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq20) qq210
   have qq212 := HeckeWeil.Money.Translate.yes _ _ qq211 (Param.r_eq u)
   have qq213 := HeckeWeil.Money.stepTL _ _ _ qq207 (HeckeWeil.Money.flipEq _ _ qq212)
   have qq214 := HeckeWeil.Money.DB.evenPos _ 110 (HeckeWeil.Money.DB.evenPos _ 100 qq213)
   have qq215 := HeckeWeil.Money.protectCut _ qq203 (HeckeWeil.Money.NormLemma.rr qq35) (HeckeWeil.Money.DB.mulScale 1 0 qq35) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper qq206 qq214
   have qq216 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq215)
   have qq217 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq140) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq144 qq149) qq216
   let qq218 := HeckeWeil.Money.scale 0 qq33
   let qq219 := qq218 + qq77
   let qq220 := HeckeWeil.Money.scale 4000 qq39
   let qq221 := qq220 + qq42
   let qq222 := qq219 + (qq143 + qq221)
   have qq223 := HeckeWeil.Money.payLeaf 2000 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   have qq224 := HeckeWeil.Money.payLeft _ _ _ qq106 _ (HeckeWeil.Money.payLeft _ _ _ qq138 _ qq223)
   have qq225 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payRight _ _ _ qq222 _ qq224)
   have qq226 := HeckeWeil.Money.payLeft _ _ _ qq77 _ (HeckeWeil.Money.payLeaf 0 2000 qq33)
   have qq227 := HeckeWeil.Money.payLeft _ _ _ (qq143 + qq221) _ qq226
   have qq228 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payLeft _ _ _ qq139 _ qq227)
   have qq229 := HeckeWeil.Money.payRight _ _ _ qq219 _ (@HeckeWeil.Money.payRight 2000 qq221 _ qq143 qq41 (@HeckeWeil.Money.payRight 2000 qq42 _ qq220 qq41 (@HeckeWeil.Money.payLeaf 2000 2000 qq41)))
   let qq230 := HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + qq138
   let qq231 := qq230 + qq106
   have qq232 := HeckeWeil.Money.payRight _ _ _ qq148 _ (HeckeWeil.Money.payLeft _ _ _ qq231 _ qq229)
   let qq238 := HeckeWeil.Money.scale 48045692 1 + qq166
   let qq239 := HeckeWeil.Money.scale 20000 qq40 + HeckeWeil.Money.scale 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let qq240 := qq238 + qq239
   let qq241 := HeckeWeil.Money.scale 40000 qq40
   let qq242 := qq241 + HeckeWeil.Money.scale 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let qq243 := qq238 + qq242
   have qq244 := HeckeWeil.Money.payScale 10000 2 qq240 qq243 qq40 (@HeckeWeil.Money.payRight 20000 _ _ _ qq40 (@HeckeWeil.Money.payLeft 20000 _ _ _ qq40 (@HeckeWeil.Money.payLeaf 20000 20000 qq40)))
   have qq248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 69320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 20000 20000 qq40)
   have qq249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 10000 qq12) _ qq248
   have qq250 := HeckeWeil.Money.payZero 20000 (HeckeWeil.Money.scale 48045692 1 + HeckeWeil.Money.scale 10000 qq12 + qq239)
   have qq255 := fun (qq233 : HeckeWeil.Money.scale 2 qq40 = HeckeWeil.Money.scale 1 qq12) (qq234 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq235 : HeckeWeil.Money.scale 10000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq236 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ qq12) => have qq245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 10000 1 _ _ qq12
     (@HeckeWeil.Money.payLeft 10000 _ _ _ qq12 (@HeckeWeil.Money.payRight 10000 qq166 _ _ qq12 (HeckeWeil.Money.payLeaf 0 10000 qq12)))) qq244 (@HeckeWeil.Money.flipEq _ _ qq233) :); have qq246 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6932 6931 _ qq243 _ (@HeckeWeil.Money.payLeft 48045692 _ qq238 qq242 _ (@HeckeWeil.Money.payLeft 48045692 _ _ qq166 _ (HeckeWeil.Money.payLeaf 0 48045692 1)))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 qq242 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ qq241 _ qq180))) qq234 :); have qq247 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ qq241 _ qq186))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ qq238 _ _
     (@HeckeWeil.Money.payLeft 48045692 _ _ qq166 _ (HeckeWeil.Money.payLeaf 0 48045692 1)))) qq235 :); have qq254 := (fun (qq237 : qq40 ≤ 0) => have qq251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq249 qq250 qq237 :);
     have qq252 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 10000 _ qq243 _ _ qq12 (@HeckeWeil.Money.payRight 10000 qq242 _ qq238 _ (@HeckeWeil.Money.payRight 10000 _ _ qq241 _ qq194))
     (@HeckeWeil.Money.payLeft 10000 qq238 _ qq242 qq12 (@HeckeWeil.Money.payRight 10000 qq166 _ _ qq12 (HeckeWeil.Money.payLeaf 0 10000 qq12))) qq236) qq251 :); have qq253 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ qq245 qq246) (HeckeWeil.Money.stepTL _ _ _ qq247 qq252) :); (HeckeWeil.Money.crash _ qq253 :) :); (HeckeWeil.Money.refuteLe _ _ qq254 :)
   have qq256 := HeckeWeil.Money.protectCut _ qq255 (HeckeWeil.Money.DB.mulScale 0 1 qq12) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper qq206
   have qq257 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq256)
   have qq258 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq225 qq228) qq232 qq257
   have qq259 := HeckeWeil.Money.payRight _ _ _ qq58 _ (@HeckeWeil.Money.payRight 2000 _ qq27 qq24 qq26 (@HeckeWeil.Money.payRight 2000 _ _ _ qq26 (@HeckeWeil.Money.payLeaf 0 2000 qq26)))
   let qq260 := qq219 + (qq143 + (qq220 + HeckeWeil.Money.scale 4000 qq41))
   let qq261 := qq260 + qq231
   have qq262 := HeckeWeil.Money.payLeft _ _ _ qq261 _ (HeckeWeil.Money.payRight _ _ _ qq147 _ qq259)
   have qq263 := HeckeWeil.Money.payRight _ _ _ qq58 _ (@HeckeWeil.Money.payLeft 2000 qq24 _ qq27 qq23 (@HeckeWeil.Money.payLeaf 2000 2000 qq23))
   have qq264 := HeckeWeil.Money.payLeft _ _ _ qq261 _ (HeckeWeil.Money.payRight _ _ _ qq147 _ qq263)
   have qq265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq26) _ (HeckeWeil.Money.payLeaf 2000 2000 qq25)
   have qq266 := HeckeWeil.Money.payRight _ _ _ qq58 _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq265)
   have qq267 := HeckeWeil.Money.payLeft _ _ _ qq261 _ (HeckeWeil.Money.payRight _ _ _ qq147 _ qq266)
   have qq268 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
   have qq269 := HeckeWeil.Money.NormLemma.tr _ _ _ qq268 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
   have qq270 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq12) qq269
   have qq271 := HeckeWeil.Money.NormLemma.ticomm qq12 (HeckeWeil.Money.NormLemma.qp 0 1)
   have qq272 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv qq12 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq270 qq271)
   have qq273 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq272 (HeckeWeil.Money.NormLemma.rr qq13)
   have qq279 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq21 55) (HeckeWeil.Money.DB.evenPos _ 100 qq213)
   let qq285 := HeckeWeil.Money.scale 0 qq51 + HeckeWeil.Money.scale 136112946768375385385349842972707284582400000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq286 := HeckeWeil.Money.payLeaf 2000 68056473384187692692674921486353642291200000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq287 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payRight _ _ _ qq137 _ qq286)
   have qq288 := HeckeWeil.Money.payLeft _ _ _ (qq50 + qq285) _ qq287
   let qq289 := qq58 + (qq24 + (HeckeWeil.Money.scale 4000 qq25 + HeckeWeil.Money.scale 0 qq26))
   let qq290 := qq147 + qq289
   have qq291 := HeckeWeil.Money.payRight _ _ _ qq290 _ (HeckeWeil.Money.payRight _ _ _ qq260 _ qq288)
   have qq292 := HeckeWeil.Money.payRight _ _ _ qq230 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 qq285 _ qq50 qq51 (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291200000 _ qq52 _ qq51
     (@HeckeWeil.Money.payLeaf 0 68056473384187692692674921486353642291200000 qq51)))
   have qq293 := HeckeWeil.Money.payRight _ _ _ qq290 _ (HeckeWeil.Money.payRight _ _ _ qq260 _ qq292)
   let qq294 := HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + (qq137 + HeckeWeil.Money.scale 2000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq295 := HeckeWeil.Money.payRight _ _ _ qq294 _ (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291200000 qq50 _ qq285 qq49
     (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 68056473384187692692674921486353642291200000 qq49))
   have qq296 := HeckeWeil.Money.payRight _ _ _ qq290 _ (HeckeWeil.Money.payRight _ _ _ qq260 _ qq295)
   have qq303 := fun (qq297 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq298 : HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq302 := (fun (qq299 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq300 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 6930 _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ qq186)) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))) qq298)
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ qq194) (@HeckeWeil.Money.payZero 10000 _) qq299) :); have qq301 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 6931 _ _ _ _ _
     (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (HeckeWeil.Money.payLeaf 0 48045692 1))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ qq180)) qq297) qq300 :); (HeckeWeil.Money.crash _ qq301 :) :); (HeckeWeil.Money.refuteLe _ _ qq302 :)
   have qq304 := HeckeWeil.Money.protectCut _ qq303 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq305 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq306 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq307 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq306
   have qq308 := HeckeWeil.Money.NormLemma.tr _ _ _ qq307 (@HeckeWeil.Money.NormLemma.ti1' _)
   have qq309 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq308
   have qq310 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq309) (HeckeWeil.Money.NormLemma.rr qq14)
   have qq311 := HeckeWeil.Money.Translate.yes _ _ qq310 (Param.t_big u)
   have qq312 := HeckeWeil.Money.DB.mulPP _ _ qq304 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq311)
   have qq313 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq312)
   have qq314 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq291 qq293) qq296 qq313
   have qq315 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 4716994170258048980529298808219170947203071999999999999999999999999999999999999999999999999999999957964034752328370705115100740674036186905055519108 1
   have qq316 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq315
   have qq317 := HeckeWeil.Money.payLeft _ _ _ qq289 _ (HeckeWeil.Money.payLeft _ _ _ qq146 _ qq316)
   let qq318 := HeckeWeil.Money.scale 136112946768375385385349842972707284582400000 qq49
   let qq319 := qq260 + (qq294 + (qq318 + qq285))
   let qq320 := HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq146 + qq289 + qq319
   have qq321 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935079317894729577999581696822108813577413868 6931 qq320 (qq290 + qq319) 1
     (HeckeWeil.Money.payLeft _ _ _ qq319 _ qq317)
   have qq322 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994694000 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774138680000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq322)
   have qq324 := HeckeWeil.Money.payLeft _ _ _ qq319 _ (HeckeWeil.Money.payLeft _ _ _ qq289 _ qq323)
   let qq325 := HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999999999999999999999999999999999999999999999999999878710433699434535960041681676235402245046133374000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq130) + qq289 + qq319
   have qq326 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935079317894729577999581696822108813577413868 10000 qq320 qq325 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq324
   have qq327 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq321 qq326 HeckeWeil.Money.LogConst.lower
   have qq328 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774138684000 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994690000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq328)
   have qq330 := HeckeWeil.Money.payLeft _ _ _ qq319 _ (HeckeWeil.Money.payLeft _ _ _ qq289 _ qq329)
   let qq331 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774138684000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq130
   let qq332 := HeckeWeil.Money.scale 68056473384187692692674921486353642291200000 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331 + qq289 + qq319
   have qq333 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935964052048724018004586470801431410927199469 10000 qq332 qq325 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq330
   have qq334 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1
   have qq335 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq334
   have qq336 := HeckeWeil.Money.payLeft _ _ _ qq289 _ (HeckeWeil.Money.payLeft _ _ _ qq331 _ qq335)
   let qq337 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964170865275139080500486090517008894189637919108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq331
   let qq338 := qq337 + qq289
   have qq339 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935964052048724018004586470801431410927199469 6932 qq332 (qq338 + qq319) 1
     (HeckeWeil.Money.payLeft _ _ _ qq319 _ qq336)
   have qq340 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq333 qq339 HeckeWeil.Money.LogConst.upper
   have qq341 := HeckeWeil.Money.payRight _ _ _ qq294 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 _ qq285 qq318 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 68056473384187692692674921486353642291200000 _)))
   have qq342 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payRight _ _ _ qq260 _ qq341)
   have qq343 := HeckeWeil.Money.payRight _ _ _ qq294 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291200000 _ qq53 qq318 qq51 (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291200000 _ qq52 _ qq51
     (@HeckeWeil.Money.payLeaf 0 68056473384187692692674921486353642291200000 qq51)))
   have qq344 := HeckeWeil.Money.payRight _ _ _ qq338 _ (HeckeWeil.Money.payRight _ _ _ qq260 _ qq343)
   have qq345 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq342 qq344 (@HeckeWeil.Money.DB.logPosLe _ qq14 (@exp_pos _) qq311)
   let qq346 := qq318 + qq53
   have qq347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 200000 200000 qq45)
   have qq348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ qq347
   have qq349 := HeckeWeil.Money.payRight _ _ _ qq260 _ (HeckeWeil.Money.payLeft _ _ _ qq346 _ qq348)
   have qq350 := HeckeWeil.Money.DB.logPosLe _ _ qq207 (HeckeWeil.Money.flipEq _ _ qq212)
   have qq351 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq338 _ qq349) (@HeckeWeil.Money.payLeft 200000 qq338 _ _ qq29 (@HeckeWeil.Money.payRight 200000 qq289 _ qq337 qq29
     (@HeckeWeil.Money.payLeft 200000 qq58 qq59 _ qq29 qq31))) qq350
   have qq352 := HeckeWeil.Money.stepTL _ _ _ qq340 (HeckeWeil.Money.stepLL _ _ _ qq345 qq351)
   have qq353 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq314 qq327) qq352
   have qq354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4000 qq25) _ (HeckeWeil.Money.payLeaf 0 2000 qq26)
   have qq355 := HeckeWeil.Money.payRight _ _ _ qq59 _ (HeckeWeil.Money.payRight _ _ _ qq24 _ qq354)
   let qq356 := HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + (qq46 + HeckeWeil.Money.scale 2000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) + qq346
   let qq357 := qq222 + qq356
   have qq358 := HeckeWeil.Money.payLeft _ _ _ qq357 _ (HeckeWeil.Money.payRight _ _ _ qq337 _ qq355)
   have qq360 := HeckeWeil.Money.payRight _ _ _ qq337 _ (@HeckeWeil.Money.payRight 2000 qq28 _ qq59 qq25 (@HeckeWeil.Money.payRight 2000 qq27 _ qq24 qq25 (@HeckeWeil.Money.payLeft 2000 _ _ _ qq25 (HeckeWeil.Money.payLeaf 2000 2000 qq25))))
   have qq361 := HeckeWeil.Money.payLeft _ _ _ qq356 _ (@HeckeWeil.Money.payRight 2000 _ _ qq219 qq37 (@HeckeWeil.Money.payLeft 2000 qq143 qq38 qq221 qq37 (@HeckeWeil.Money.payLeaf 0 2000 qq37)))
   let qq362 := qq337 + qq60
   have qq363 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq20) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have qq364 := HeckeWeil.Money.NormLemma.tr _ _ _ qq363 (HeckeWeil.Money.NormLemma.rpnat qq20 99)
   have qq365 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq20 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) qq364
   have qq366 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq365 (HeckeWeil.Money.NormLemma.qp_nat 109)
   have qq367 := HeckeWeil.Money.NormLemma.tr _ _ _ qq366 (HeckeWeil.Money.NormLemma.rpnat qq21 109)
   have qq368 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 110))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 110) qq367
   have qq369 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq12) qq368
   have qq370 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq369
   have qq371 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 111))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 111)
     (@HeckeWeil.Money.NormLemma.tr _ _ qq22 (@HeckeWeil.Money.NormLemma.co₂ _ _ qq21 _ _ qq365 (@HeckeWeil.Money.NormLemma.qp_nat 110)) (@HeckeWeil.Money.NormLemma.rpnat qq21 110))
   have qq372 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq371 (HeckeWeil.Money.NormLemma.rr qq13)
   have qq373 := HeckeWeil.Money.NormLemma.tr _ _ _ qq372 (HeckeWeil.Money.NormLemma.ticomm qq22 qq13)
   have qq374 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq370 qq373
   have qq377 := HeckeWeil.Money.payLeaf 0 2000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payRight _ _ _ qq46 _ qq377)
   let qq379 := qq38 + qq221
   have qq380 := HeckeWeil.Money.payRight _ _ _ (qq219 + qq379) _ (HeckeWeil.Money.payLeft _ _ _ qq346 _ qq378)
   have qq381 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq382 := HeckeWeil.Money.Bridge.cmpLe _ _ _ qq381 _ _ _ (HeckeWeil.Money.Bridge.right qq12) qq304 qq206
   have qq383 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq362 _ qq380) (@HeckeWeil.Money.payRight 2000 _ _ qq362 qq33 (@HeckeWeil.Money.payLeft 2000 _ _ _ qq33
     (@HeckeWeil.Money.payLeft 2000 qq219 qq78 qq379 qq33 qq226))) qq382
   let qq385 := qq78 + qq379
   have qq386 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291200000 68056473384187692692674921486353642291200000 qq49
   let qq387 := HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + (qq46 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq388 := HeckeWeil.Money.payRight _ _ _ qq387 _ (HeckeWeil.Money.payLeft _ _ _ qq53 _ qq386)
   let qq389 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359504407540471804660479358171341401987412284000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq130
   let qq390 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq389 + qq60
   have qq391 := HeckeWeil.Money.payRight _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq385 _ qq388)
   have qq392 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 68056473384187692692674921486353642291200000 1
   have qq393 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq392
   have qq394 := HeckeWeil.Money.payLeft _ _ _ qq60 _ (HeckeWeil.Money.payLeft _ _ _ qq389 _ qq393)
   let qq395 := qq387 + qq346
   let qq396 := qq385 + qq395
   have qq397 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq391 (HeckeWeil.Money.payLeft _ _ _ qq396 _ qq394)
   have qq398 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774138684000 8711228593176024664662389950253266213273600000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq399 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964170865275139080500486090517008894189637919108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq130 _ qq398)
   have qq400 := HeckeWeil.Money.payLeft _ _ _ qq396 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq399)
   let qq401 := qq362 + qq396
   have qq402 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291200000 128 qq401
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964170865275139080500486090517008894189637919108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq389 + qq60 + qq396) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq400
   have qq403 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq397 (HeckeWeil.Money.payNeg _ _ _ _ qq402)
   let qq404 := qq385 + (qq387 + qq54)
   let qq405 := qq49 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq406 := HeckeWeil.Money.payScale 200000 340282366920938463463374607431768211456 (qq390 + qq404) qq401 qq405 qq403
   have qq407 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359504407540471804660479358171341401987412284000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq122
   have qq408 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq407
   have qq409 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq408)
   have qq410 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq406 qq409 (@HeckeWeil.Money.Bridge.tangent _ qq15 qq49 (@HeckeWeil.Money.Bridge.right qq15) 128 qq312)
   have qq411 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291204000 68056473384187692692674921486353642291202000 (log 1)
   have qq412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359504407540471804660479358171341401987412284000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq16 _ qq411)
   have qq413 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq412
   have qq414 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq413)
   have qq415 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359504407540471804660479358171341401987412284000 136112946768375385385349842972707284582404000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq416 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq415)
   have qq417 := HeckeWeil.Money.payLeft _ _ _ qq404 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq416)
   let qq418 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994688000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq17) + qq60
   have qq419 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291202000 2
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359504407540471804660479358171341401987412284000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq17) + qq60 + qq404) (qq418 + qq404) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq417
   have qq420 := HeckeWeil.Money.payLeaf 0 68056473384187692692674921486353642291202000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payRight _ _ _ qq46 _ qq420)
   have qq422 := HeckeWeil.Money.payRight _ _ _ qq385 _ (HeckeWeil.Money.payLeft _ _ _ qq54 _ qq421)
   have qq423 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq419 (HeckeWeil.Money.payRight _ _ _ qq418 _ qq422)
   have qq428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 88630000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2500 1)
   have qq433 := fun (qq424 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq425 : HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq427 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq424 :);
     have qq430 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 2500 30715692 _))) qq425 :); have qq432 := (fun (qq426 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have qq429 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 88630000 10000 _))) qq428 qq426 :);
     have qq431 := (HeckeWeil.Money.stepTT _ _ _ qq427 (HeckeWeil.Money.stepTT _ _ _ qq429 qq430) :); (HeckeWeil.Money.crash _ qq431 :) :); (HeckeWeil.Money.refuteLt _ _ qq432 :)
   have qq434 := HeckeWeil.Money.protectCut _ qq433 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have qq435 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq381 2) HeckeWeil.Money.DB.onePos qq434
   have qq436 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq414 qq423 qq435
   have qq437 := HeckeWeil.Money.payRight _ _ _ qq38 _ (@HeckeWeil.Money.payLeft 2000 _ qq220 qq42 qq39 (@HeckeWeil.Money.payLeaf 2000 2000 qq39))
   have qq438 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (HeckeWeil.Money.payRight _ _ _ qq78 _ qq437)
   have qq439 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939359640520487240180045864708014314109271994688000 2000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq440 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999999999999999999999999999999999999999999999999999999957964102808801754892807793415595522540547346719108 1 + HeckeWeil.Money.scale 68056473384187692692674921486353642291200000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq17 _ qq439)
   have qq441 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq60 _ qq440)
   have qq442 := HeckeWeil.Money.payScale 2000 1 (qq418 + qq80) (qq61 + qq80) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq441
   have qq443 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq442 (HeckeWeil.Money.payRight _ _ _ qq61 _ qq73)
   have qq448 := fun (qq444 : 0 < qq36) => have qq447 := (fun (qq445 : qq35 ≤ 0) => have qq446 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 qq35) qq445 :); (HeckeWeil.Money.absurdLe _ _ qq446 qq444 :) :);
     (HeckeWeil.Money.refuteLe _ _ qq447 :)
   let qq451 := HeckeWeil.Money.scale 2 qq12
   let qq453 := HeckeWeil.Money.scale 2 qq34
   have qq454 := HeckeWeil.Money.payLeft _ _ _ (qq453 + HeckeWeil.Money.scale 0 qq35) _ (HeckeWeil.Money.payLeaf 2 2 qq12)
   have qq455 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq35) _ (HeckeWeil.Money.payLeaf 2 2 qq34)
   have qq456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq12) _ qq455
   have qq458 := HeckeWeil.Money.payScale 1 2 (qq451 + (HeckeWeil.Money.scale 4 qq34 + HeckeWeil.Money.scale 0 qq35)) (HeckeWeil.Money.scale 4 qq12 + (HeckeWeil.Money.scale 4 qq34 + HeckeWeil.Money.scale 0 qq35)) qq12
     (@HeckeWeil.Money.payLeft 2 qq451 _ _ qq12 (HeckeWeil.Money.payLeaf 2 2 qq12))
   have qq459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq34) _ (HeckeWeil.Money.payLeaf 0 1 qq35)
   have qq464 := fun (qq449 : qq35 = qq35) (qq450 : qq451 ≤ qq35) => have qq457 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq451 qq35 (@HeckeWeil.Money.payRight 2 _ _ qq453 qq35
     (@HeckeWeil.Money.payLeaf 0 2 qq35))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq454 qq456) (HeckeWeil.Money.weakenEq _ _ qq449) :); have qq460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq458
     (HeckeWeil.Money.payRight _ _ _ qq451 _ qq459) qq450 :); have qq463 := (fun (qq452 : qq453 < qq35) => have qq461 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq34 (@HeckeWeil.Money.payRight 2 _ _ qq451 qq34
     (@HeckeWeil.Money.payLeft 2 qq453 _ _ qq34 (HeckeWeil.Money.payLeaf 2 2 qq34)))) (@HeckeWeil.Money.payRight 1 _ _ qq451 qq35 (@HeckeWeil.Money.payRight 1 _ _ qq453 qq35 (@HeckeWeil.Money.payLeaf 1 1 qq35))) qq452 :);
     have qq462 := (HeckeWeil.Money.stepLT _ _ _ qq457 (HeckeWeil.Money.stepLT _ _ _ qq460 qq461) :); (HeckeWeil.Money.crash _ qq462 :) :); (HeckeWeil.Money.refuteLt _ _ qq463 :)
   let qq466 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq33
   have qq471 := fun (qq465 : qq466 ≤ qq39) (qq467 : 0 < qq35) => have qq470 := (fun (qq468 : qq35 < qq451) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ qq35 qq39 (HeckeWeil.Money.Bridge.right qq35) _ qq451 qq466
     (@HeckeWeil.Money.Bridge.dyadic _ qq12 qq33 (HeckeWeil.Money.Bridge.right qq12) 1) qq467 qq468) qq465 :); (HeckeWeil.Money.refuteLt _ _ qq470 :)
   let qq492 := HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq15
   let qq493 := qq492 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1)
   let qq494 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq493
   let qq495 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq494
   let qq496 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq23
   let qq497 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq25 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq26
   let qq498 := qq496 + qq497
   have qq499 := HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq29
   let qq500 := HeckeWeil.Money.scale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 qq30
   have qq501 := HeckeWeil.Money.payLeft _ _ _ qq498 _ (HeckeWeil.Money.payRight _ _ _ qq500 _ qq499)
   let qq502 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq33
   let qq503 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq37
   let qq504 := qq502 + qq503
   let qq505 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq39
   let qq506 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq41
   let qq507 := qq506 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let qq508 := qq505 + qq507
   let qq509 := qq504 + qq508
   let qq510 := HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq45
   let qq511 := qq510 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq512 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq49
   let qq513 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq51
   let qq514 := qq513 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq515 := qq512 + qq514
   let qq516 := qq509 + (qq511 + qq515)
   have qq517 := HeckeWeil.Money.payLeft _ _ _ qq516 _ (HeckeWeil.Money.payRight _ _ _ qq495 _ qq501)
   let qq518 := qq500 + qq57
   let qq519 := qq500 + HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq29
   let qq520 := qq519 + qq498
   let qq521 := qq495 + qq520
   have qq522 := HeckeWeil.Money.payScale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 100 (qq495 + (qq518 + qq498) + qq516)
     (qq521 + qq516) qq29 qq517
   have qq523 := HeckeWeil.Money.payRight _ _ _ qq495 _
     (@HeckeWeil.Money.payLeft 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 qq518 _ qq498 qq30
     (@HeckeWeil.Money.payLeft 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 qq500 _ qq57 qq30
     (@HeckeWeil.Money.payLeaf 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997194974184526312429824806534780225326279557120 qq30)))
   have qq525 := HeckeWeil.Money.payRight _ _ _ qq495 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq498 _ qq518 qq23
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq496 _ qq497 qq23
     (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq23)))
   let qq527 := qq518 + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq23 + qq497)
   have qq528 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq529 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq528
   have qq530 := HeckeWeil.Money.payLeft _ _ _ qq527 _ (HeckeWeil.Money.payLeft _ _ _ qq494 _ qq529)
   let qq531 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq494 + qq527
   let qq532 := qq531 + qq516
   have qq533 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq532 (qq495 + qq527 + qq516) 1
     (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq530)
   have qq534 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ qq534
   have qq536 := HeckeWeil.Money.payLeft _ _ _ qq527 _ (HeckeWeil.Money.payLeft _ _ _ qq494 _ qq535)
   have qq537 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq532 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq494 + qq527 + qq516)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq536)
   have qq539 := HeckeWeil.Money.payRight _ _ _ qq511 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq514 _ qq512 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq513 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have qq540 := HeckeWeil.Money.payRight _ _ _ qq531 _ (HeckeWeil.Money.payRight _ _ _ qq509 _ qq539)
   have qq542 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168
     (log 1)
   have qq543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq542)
   have qq544 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq543
   let qq545 := qq512 + (qq513 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq546 := qq511 + qq545
   let qq547 := qq509 + qq546
   have qq548 := HeckeWeil.Money.payLeft _ _ _ qq547 _ (HeckeWeil.Money.payLeft _ _ _ qq527 _ qq544)
   have qq552 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log 1)
   have qq553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq552)
   have qq554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq553
   have qq555 := HeckeWeil.Money.payLeft _ _ _ qq547 _ (HeckeWeil.Money.payLeft _ _ _ qq527 _ qq554)
   have qq556 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq557 := HeckeWeil.Money.payLeft _ _ _ (qq492 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666617305079666204052531027237196209415400718336 (log 1)) _ qq556
   have qq558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq557
   have qq559 := HeckeWeil.Money.payLeft _ _ _ qq547 _ (HeckeWeil.Money.payLeft _ _ _ qq527 _ qq558)
   have qq560 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq555 (HeckeWeil.Money.payNeg _ _ _ _ qq559)
   have qq561 := HeckeWeil.Money.payRight _ _ _ qq504 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq507 _ qq505 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq506 _
     (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _)))
   have qq562 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (qq492 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log 1))) + qq527) _ (HeckeWeil.Money.payLeft _ _ _ qq546 _ qq561)
   have qq564 := HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq15
   have qq565 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log 1)) _ qq564
   have qq566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq565
   have qq567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq566
   let qq568 := qq505 + (qq506 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log (HeckeWeil.Money.NormLemma.qp 0 1)))
   let qq569 := qq504 + qq568
   have qq570 := HeckeWeil.Money.payLeft _ _ _ (qq569 + qq546) _ (HeckeWeil.Money.payLeft _ _ _ qq527 _ qq567)
   have qq571 := HeckeWeil.Money.payRight _ _ _ qq569 _
     (@HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq511 _ qq545 qq45
     (@HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq510 _ _ qq45
     (@HeckeWeil.Money.payLeaf 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq45)))
   let qq572 := qq129 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log 1)
   let qq573 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq572) + qq527
   let qq575 := HeckeWeil.Money.scale 62952237880373615740724302374877119119359999999999999999999999999999999999999999999999999999999999438994836905262485964961306956045065255911424000 qq45
   let qq576 := qq575 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq577 := qq576 + qq545
   have qq578 := HeckeWeil.Money.payLeft _ _ _ qq577 _
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq504 qq568 qq37
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq143 qq503 qq502 qq37
     (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq37)))
   have qq579 := HeckeWeil.Money.payLeaf 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq580 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq579)
   have qq581 := HeckeWeil.Money.payLeft _ _ _ (qq502 + qq143 + qq568 + qq577) _ (HeckeWeil.Money.payLeft _ _ _ qq527 _ qq580)
   have qq582 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq39
   have qq583 := HeckeWeil.Money.payLeft _ _ _ (qq506 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
     (HeckeWeil.Money.NormLemma.qp 0 1))) _ qq582
   have qq584 := HeckeWeil.Money.payRight _ _ _ (qq502 + qq143) _ qq583
   let qq585 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq572)
   let qq586 := qq585 + qq527
   have qq587 := HeckeWeil.Money.payRight _ _ _ qq586 _ (HeckeWeil.Money.payLeft _ _ _ qq577 _ qq584)
   let qq589 := qq218 + qq143
   let qq590 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq39
   have qq591 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 0 1))
   have qq592 := HeckeWeil.Money.payRight _ _ _ qq590 _ (HeckeWeil.Money.payRight _ _ _ qq506 _ qq591)
   have qq593 := HeckeWeil.Money.payLeft _ _ _ qq577 _ (HeckeWeil.Money.payRight _ _ _ qq589 _ qq592)
   have qq594 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq33
   have qq595 := HeckeWeil.Money.payLeft _ _ _ (qq590 + (qq506 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
     (HeckeWeil.Money.NormLemma.qp 0 1)))) _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq594)
   have qq596 := HeckeWeil.Money.payRight _ _ _ qq586 _ (HeckeWeil.Money.payLeft _ _ _ qq577 _ qq595)
   have qq597 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq586 _ qq593) qq596
   have qq598 := HeckeWeil.Money.payRight _ _ _ qq589 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq507 _ qq590 qq41
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq506 _ _ qq41
     (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq41)))
   have qq599 := HeckeWeil.Money.payRight _ _ _ qq586 _ (HeckeWeil.Money.payLeft _ _ _ qq577 _ qq598)
   have qq601 := HeckeWeil.Money.payRight _ _ _ qq518 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq497 qq496 qq26
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ qq26
     (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq26)))
   let qq602 := qq589 + (qq590 + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq41 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 0 1))))
   let qq603 := qq602 + qq577
   have qq604 := HeckeWeil.Money.payLeft _ _ _ qq603 _ (HeckeWeil.Money.payRight _ _ _ qq585 _ qq601)
   have qq605 := HeckeWeil.Money.payRight _ _ _ qq585 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq498 _ qq518 qq23
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq496 _ qq497 qq23
     (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq23)))
   have qq606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq604 (HeckeWeil.Money.payLeft _ _ _ qq603 _ qq605)
   have qq607 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq25
   have qq608 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq26) _ qq607
   have qq609 := HeckeWeil.Money.payRight _ _ _ qq518 _ (HeckeWeil.Money.payRight _ _ _ qq496 _ qq608)
   have qq610 := HeckeWeil.Money.payLeft _ _ _ qq603 _ (HeckeWeil.Money.payRight _ _ _ qq585 _ qq609)
   have qq614 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq615 := HeckeWeil.Money.payLeft _ _ _ (qq512 + (HeckeWeil.Money.scale 0 qq51 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq575 _ qq614)
   let qq616 := qq518 + (qq496 + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq25 + HeckeWeil.Money.scale 0 qq26))
   let qq617 := qq585 + qq616
   have qq618 := HeckeWeil.Money.payRight _ _ _ qq617 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq615)
   have qq619 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq51
   have qq620 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq619
   have qq621 := HeckeWeil.Money.payRight _ _ _ qq576 _ (HeckeWeil.Money.payRight _ _ _ qq512 _ qq620)
   have qq622 := HeckeWeil.Money.payRight _ _ _ qq617 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq621)
   let qq623 := qq575 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq624 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq49
   have qq625 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq51 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq624
   have qq626 := HeckeWeil.Money.payRight _ _ _ qq602 _ (HeckeWeil.Money.payRight _ _ _ qq623 _ qq625)
   have qq628 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq629 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq572 _ qq628)
   let qq630 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq49
   let qq631 := qq602 + (qq623 + (qq630 + (HeckeWeil.Money.scale 0 qq51 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have qq632 := HeckeWeil.Money.payLeft _ _ _ qq631 _ (HeckeWeil.Money.payLeft _ _ _ qq616 _ qq629)
   let qq633 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq572
   let qq634 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq633 + qq616 + qq631
   have qq635 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq634 (qq617 + qq631) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq632
   have qq636 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have qq637 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq636
   have qq638 := HeckeWeil.Money.payLeft _ _ _ qq616 _ (HeckeWeil.Money.payLeft _ _ _ qq633 _ qq637)
   let qq639 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq633
   let qq640 := qq639 + qq616
   have qq641 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq634 (qq640 + qq631) 1
     (HeckeWeil.Money.payLeft _ _ _ qq631 _ qq638)
   have qq643 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq644 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq51) _ qq643
   have qq645 := HeckeWeil.Money.payRight _ _ _ qq623 _ (HeckeWeil.Money.payRight _ _ _ qq630 _ qq644)
   have qq646 := HeckeWeil.Money.payRight _ _ _ qq640 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq645)
   have qq647 := HeckeWeil.Money.payRight _ _ _ qq602 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq623 qq51 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq514 qq630 qq51
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq513 _ qq51 qq619)))
   have qq649 := HeckeWeil.Money.payLeaf 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq45
   have qq650 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq649
   have qq651 := HeckeWeil.Money.payLeft _ _ _ (qq630 + qq514) _ qq650
   have qq652 := HeckeWeil.Money.payRight _ _ _ qq640 _ (HeckeWeil.Money.payRight _ _ _ qq602 _ qq651)
   have qq654 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq26
   have qq655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq25) _ qq654
   have qq656 := HeckeWeil.Money.payRight _ _ _ qq519 _ (HeckeWeil.Money.payRight _ _ _ qq496 _ qq655)
   let qq657 := qq590 + qq507
   let qq658 := qq510 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq659 := qq658 + (qq630 + qq514)
   let qq660 := qq589 + qq657 + qq659
   have qq661 := HeckeWeil.Money.payLeft _ _ _ qq660 _ (HeckeWeil.Money.payRight _ _ _ qq639 _ qq656)
   have qq665 := HeckeWeil.Money.payRight _ _ _ qq639 _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq498 _ qq519 qq25
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq497 _ qq496 qq25
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ qq25 qq607)))
   have qq666 := HeckeWeil.Money.payLeft _ _ _ qq659 _
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq589 _ qq657 qq37
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq143 qq503 qq218 qq37
     (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq37)))
   have qq667 := HeckeWeil.Money.payRight _ _ _ (qq639 + qq520) _ qq666
   have qq669 := HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955710267 qq15
   have qq670 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log 1)) _ qq669
   have qq671 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq670
   have qq672 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq671
   let qq673 := qq218 + qq503
   have qq674 := HeckeWeil.Money.payLeft _ _ _ (qq673 + qq657 + qq659) _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq672)
   let qq676 := HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955710267 qq15 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log 1)
   let qq677 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq676) + qq520
   have qq678 := HeckeWeil.Money.payRight _ _ _ qq677 _ (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq659 qq39
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq508 qq657 qq673 qq39
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq505 qq590 qq507 qq39 qq582)))
   have qq679 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq680 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq676 _ qq679)
   let qq681 := qq673 + qq508 + qq659
   have qq682 := HeckeWeil.Money.payLeft _ _ _ qq681 _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq680)
   let qq683 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq676) + qq520
   have qq684 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 1 (qq677 + qq681) (qq683 + qq681) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) qq682
   have qq685 := HeckeWeil.Money.payRight _ _ _ qq683 _
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq509 qq659 qq33
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq673 qq504 qq508 qq33
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq218 qq502 qq503 qq33 qq594)))
   let qq687 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq676
   let qq688 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq687 + qq520
   have qq689 := HeckeWeil.Money.payRight _ _ _ qq688 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq659 qq509 qq49 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq515 _ qq658 qq49
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq512 qq630 qq514 qq49 qq624)))
   have qq690 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have qq691 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq690
   have qq692 := HeckeWeil.Money.payLeft _ _ _ qq520 _ (HeckeWeil.Money.payLeft _ _ _ qq687 _ qq691)
   let qq693 := qq509 + qq659
   have qq694 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq689 (HeckeWeil.Money.payLeft _ _ _ qq693 _ qq692)
   have qq695 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq696 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq676 _ qq695)
   have qq697 := HeckeWeil.Money.payLeft _ _ _ qq693 _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq696)
   let qq698 := qq683 + qq693
   have qq699 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq698
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq687 + qq520 + qq693) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq697
   have qq700 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq694 (HeckeWeil.Money.payNeg _ _ _ _ qq699)
   let qq701 := qq509 + (qq658 + qq515)
   have qq702 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq688 + qq701) qq698 qq405 qq700
   have qq703 := HeckeWeil.Money.payLeaf 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955710267 1733 qq15
   have qq704 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log 1)) _ qq703
   have qq705 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq704
   have qq706 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq705
   have qq707 := HeckeWeil.Money.payLeft _ _ _ qq701 _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq706)
   have qq709 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 589709341873986357182028194679254310453248 (log 1)
   have qq710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq492 _ qq709)
   have qq711 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq710
   have qq712 := HeckeWeil.Money.payLeft _ _ _ qq701 _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq711)
   have qq713 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have qq714 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq493 _ qq713)
   have qq715 := HeckeWeil.Money.payLeft _ _ _ qq701 _ (HeckeWeil.Money.payLeft _ _ _ qq520 _ qq714)
   have qq716 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq493) + qq520 + qq701) (qq521 + qq701) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq715
   have qq717 := HeckeWeil.Money.payRight _ _ _ qq521 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq509 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq658 qq511 qq515 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq510 _ qq614)))
   have qq723 := fun (qq472 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq473 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq405 ≤ qq15)
     (qq474 : qq49 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq51) (qq475 : 0 < qq15) (qq476 : qq25 < qq37) (qq477 : qq25 = qq26 + qq23) (qq478 : qq41 ≤ qq26) (qq479 : qq41 = log (HeckeWeil.Money.NormLemma.qp 0 1) + qq33)
     (qq480 : qq37 = log (HeckeWeil.Money.NormLemma.qp 1 0) + qq39) (qq481 : qq45 ≤ qq29) (qq482 : qq45 = qq15) (qq483 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq51) (qq484 : log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (qq485 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq486 : log 1 = 0) (qq487 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq488 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq489 : qq23 = HeckeWeil.Money.scale 111 qq30) (qq490 : qq30 = HeckeWeil.Money.scale 100 qq29) => have qq524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq522 (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq523)
     (HeckeWeil.Money.flipEq _ _ qq490) :); have qq526 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 111 _ _ qq30 (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq523))
     (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq525) (HeckeWeil.Money.flipEq _ _ qq489) :); have qq538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq533 qq537 (@HeckeWeil.Money.flipEq _ _ qq488) :); have qq541 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ qq516 _ qq536) qq540 (@HeckeWeil.Money.flipEq _ _ qq487) :); have qq549 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 _) qq548 (HeckeWeil.Money.flipEq _ _ qq486) :);
     have qq550 := (HeckeWeil.Money.stepLL _ _ _ qq538 (HeckeWeil.Money.stepLL _ _ _ qq541 qq549) :); have qq551 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq524 qq526) qq550 :);
     have qq563 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq560 qq562 (@HeckeWeil.Money.flipEq _ _ qq484) :); have qq574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq570 (HeckeWeil.Money.payRight _ _ _ qq573 _ qq571)
     (HeckeWeil.Money.flipEq _ _ qq482) :); have qq588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq573 _ qq578) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq581 qq587) (@HeckeWeil.Money.weakenEq qq37 _ qq480) :);
     have qq600 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq597 qq599 (@HeckeWeil.Money.flipEq qq41 _ qq479) :); have qq611 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq606 qq610 (@HeckeWeil.Money.flipEq qq25 _ qq477) :);
     have qq612 := (HeckeWeil.Money.stepLL _ _ _ qq588 (HeckeWeil.Money.stepLL _ _ _ qq600 qq611) :); have qq613 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq563 qq574) qq612 :);
     have qq627 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq618 qq622) (HeckeWeil.Money.payRight _ _ _ qq617 _ qq626) (@HeckeWeil.Money.flipEq qq49 _ qq474) :);
     have qq642 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq635 qq641 qq485 :); have qq648 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq646 (HeckeWeil.Money.payRight _ _ _ qq640 _ qq647) qq483 :);
     have qq653 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq652
     (@HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq640 _ _ qq29
     (@HeckeWeil.Money.payRight 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq616 _ qq639 qq29
     (@HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955712000 qq518 qq519 _ qq29
     (HeckeWeil.Money.payRight _ _ _ qq500 _ qq499)))) qq481 :); have qq662 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ qq41
     (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq602 _ qq41 qq598)) qq661 qq478 :);
     have qq663 := (HeckeWeil.Money.stepLL _ _ _ qq648 (HeckeWeil.Money.stepLL _ _ _ qq653 qq662) :); have qq664 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq627 qq642) qq663 :);
     have qq668 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq660 _ qq665) qq667 qq476 :); have qq675 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999719497418452631242982480653478022532627955710267 _) qq674 qq475 :);
     have qq708 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq702 qq707 qq473 :); have qq718 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq712 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq716 qq717) qq472 :); have qq722 := (fun (qq491 : qq39 < qq466) =>
     have qq686 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq678 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq684 qq685) qq491 :); have qq719 := (HeckeWeil.Money.stepTL _ _ _ qq686 (HeckeWeil.Money.stepLL _ _ _ qq708 qq718) :);
     have qq720 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq668 qq675) qq719 :); have qq721 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq551 qq613) (HeckeWeil.Money.stepTT _ _ _ qq664 qq720) :);
     (HeckeWeil.Money.crash _ qq721 :) :); (HeckeWeil.Money.refuteLt _ _ qq722 :)
   have qq724 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq737 := fun (qq2 : AutC) (qq3 : qq2 ∈ inertia e ∧ ¬Fixes qq2 L) => have qq735 := (fun (qq4 : qq2 ∈ inertia e) (qq5 : ¬Fixes qq2 L) => have qq8 := (fun (qq6 : Unram (↥L) q) => qq5 (@Iff.mp _ _
     (@Pads.unram_iff_inertia L q pads qqi3) qq6 e qq2 qq4) :); have qq9 := (@Ready.protect _ _ _ qqi1 qqi2 _ _ qqi3 r _ hq qq8 :); have qq276 := (fun (qq274 : @Eq (Ram.Orbit L e) (Ram.mk L ⟨qq2, qq4⟩) (@OfNat.ofNat (Ram.Orbit L e)
     (nat_lit 1) (@One.toOfNat1 (Ram.Orbit L e) Ram.instOneOrbit))) => qq5 (Iff.mp (@Ram.mk_eq_one q L e (⟨qq2, qq4⟩)) qq274) :); have qq277 := (@Exists.intro (Ram.Orbit L e) (fun (a : Ram.Orbit L e) => @Ne (Ram.Orbit L e) a (@OfNat.ofNat
     (Ram.Orbit L e) (nat_lit 1) (@One.toOfNat1 (Ram.Orbit L e) Ram.instOneOrbit))) (Ram.mk L ⟨qq2, qq4⟩) qq276 :); have qq278 := (HeckeWeil.Money.Translate.yes _ _ qq273 (@Ram.diff_lb _ _ qqi3 _ qq277) :);
     have qq280 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ qq256 qq278) qq279 :); have qq281 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq280) :); have qq282 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq262 qq264) qq267 qq281 :); have qq283 := (HeckeWeil.Money.stepLL _ _ _ qq217 (HeckeWeil.Money.stepLL _ _ _ qq258 qq282) :); have qq284 := (HeckeWeil.Money.stepLL _ _ _ qq102
     (HeckeWeil.Money.stepLL _ _ _ qq136 qq283) :); have qq359 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2000 _ _ _ qq41 (@HeckeWeil.Money.payLeft 2000 qq222 qq260 _ qq41 qq229)) qq358
     (HeckeWeil.Money.DB.logPosLe _ _ qq256 qq278) :); have qq733 := (fun (qq10 : (¬2 * (qq12 + Param.P u ^ 110) ≤ Param.P u ^ 111 * qq13 :)) => have qq375 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq374 qq10) :);
     have qq376 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq357 _ qq360) (HeckeWeil.Money.payRight _ _ _ qq362 _ qq361) (HeckeWeil.Money.DB.logPosLt _ _ qq280 qq375) :);
     have qq384 := (HeckeWeil.Money.stepLT _ _ _ qq359 (HeckeWeil.Money.stepTL _ _ _ qq376 qq383) :); have qq725 := (HeckeWeil.Money.protectCut _ qq723 qq435 (@HeckeWeil.Money.Bridge.tangent _ qq15 qq49
     (@HeckeWeil.Money.Bridge.right qq15) 128 qq312) (HeckeWeil.Money.DB.mulLogP _ _ qq312) qq312 (HeckeWeil.Money.DB.logPosLt _ _ qq280 qq375) (HeckeWeil.Money.DB.mulLogP _ _ qq280) (HeckeWeil.Money.DB.logPosLe _ _ qq256 qq278)
     (HeckeWeil.Money.DB.mulLogP _ _ qq256) (HeckeWeil.Money.DB.mulLogP _ _ qq215) qq350 (HeckeWeil.Money.DB.rpLog _ _ _ qq132 qq133) (@HeckeWeil.Money.DB.logPosLe _ qq14 (@exp_pos _) qq311)
     (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper log_one (@log_exp _) qq724 (HeckeWeil.Money.DB.powLog qq21 111) (HeckeWeil.Money.DB.powLog qq20 100) :); have qq726 := (HeckeWeil.Money.protectCut _ qq471 qq725
     (HeckeWeil.Money.protectCut _ qq448 qq215) :); have qq727 := (HeckeWeil.Money.protectCut _ qq464 (HeckeWeil.Money.NormLemma.rr qq35) qq726 :); have qq728 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right qq35) _ qq453 _ (@HeckeWeil.Money.Bridge.dyadic _ qq34 _ (@HeckeWeil.Money.Bridge.right qq34) 1) (HeckeWeil.Money.protectCut _ qq448 qq215) qq727 :); have qq729 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ qq418 _ qq438) qq443 qq728 :); have qq730 := (HeckeWeil.Money.stepLL _ _ _ qq410 (HeckeWeil.Money.stepLL _ _ _ qq436 qq729) :); have qq731 := (HeckeWeil.Money.stepTT _ _ _ qq353
     (HeckeWeil.Money.stepTL _ _ _ qq384 qq730) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq284 qq731) :) :); (LE.le.trans (And.right qq9) (Classical.byContradiction qq733) :) :);
     (@And.casesOn _ _ ((fun x => diffLog (↥K) q ≤ Param.P u ^ 111 * qq13 : (qq2 ∈ inertia e ∧ ¬Fixes qq2 L → Prop)) :) qq3 qq735 :)
   exact @Exists.casesOn _ _ ((fun x => diffLog (↥K) q ≤ Param.P u ^ 111 * qq13 : ((∃ g ∈ inertia e, ¬Fixes g L) → Prop)) :) qq1 qq737)

lemma light (t : u.Index → Term E)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (small : Nat.card ι ≤ u.d+1)
    (r : ∀ i, Ready B (L i))
    (h : ∀ j, ∃ i, (t j).Over (L i)) :
    B.Light (fun j => (t j).z) := by
  classical
  intro s hs
  let := Fintype.ofFinite ι
  refine le_trans (b := ∑ q ∈ s, u.P ^ 111 * ∑ i, diffLog (L i) q) ?_ ?_
  · apply Finset.sum_le_sum
    intro q hq
    conv_rhs =>
      arg 2
      arg 2
      ext i
      rw [Ram.diffLog_avg_up _ (IntermediateField.inclusion (r i).le).toRingHom]
    rw [← Finset.expect_sum_comm, Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    obtain ⟨e,rfl⟩ := padRes_surjective K q w
    change _ ≤ u.P ^ 111 * ∑ i, localDiff (L i) e
    have hP := pow_nonneg u.P_pos.le 111
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j,σ,τ,hi,hne⟩ := hex
        obtain ⟨i,hh⟩ := h j
        exact (hh.pay (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg (fun _ _ => Ram.diff_nonneg _ _))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3
     have q1 := @Finset.mul_sum Nat.Primes ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring s (fun q => ∑ i, diffLog (↥(L i)) q) (Param.P u ^ 111 :)
     have q2 := @congrArg _ Prop _ _ (fun _a => _a ≤ Param.P u ^ Param.A :) (Eq.symm q1)
     have q3 := @Finset.sum_comm ι ℝ Nat.Primes CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring.toAddCommMonoid s Finset.univ (fun i i_1 => diffLog (↥(L i_1)) i)
     have q4 := @congrArg _ Prop _ _ (fun _a => Param.P u ^ 111 * _a ≤ Param.P u ^ Param.A :) q3
     have q5 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have q6 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have q10 := fun (q7 : ι) (q8 : q7 ∈ Finset.univ) => LE.le.trans (@sum_diffLog_le _ (qi3 q7) s) (@Ready.disc _ _ _ qi1 qi2 _ _ (qi3 q7) (r q7))
     have q11 := @pow_nonneg _ _ _ _ Real.instZeroLEOneClass q5 (LT.lt.le (Param.P_pos u)) 111
     have q12 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q5 (@Finset.sum_le_sum _ _ _ _ _ _ _ q6 q10) q11
     have q13 := @Finset.sum_const ι ℝ Finset.univ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring.toAddCommMonoid (Param.P u ^ 900 :)
     have q14 := @congrArg _ Prop _ _ (fun _a => Param.P u ^ 111 * _a ≤ Param.P u ^ Param.A :) q13
     have q15 := @nsmul_eq_mul ℝ semiring.toNonAssocSemiring (Finset.card (α := ι) Finset.univ) (Param.P u ^ 900 :)
     have q16 := @congrArg _ Prop _ _ (fun _a => Param.P u ^ 111 * _a ≤ Param.P u ^ Param.A :) q15
     have q17 := @congrArg _ Prop _ _ (fun _a => Param.P u ^ 111 * (Nat.cast _a * Param.P u ^ 900) ≤ Param.P u ^ Param.A :) (@Finset.card_univ ι this)
     have q18 := @congrArg _ Prop _ _ (fun _a => Param.P u ^ 111 * (Nat.cast _a * Param.P u ^ 900) ≤ Param.P u ^ Param.A :) (Eq.symm (@Nat.card_eq_fintype_card ι this))
     let q20 : ℝ := Nat.cast u.t
     let q21 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q20
     let q22 := HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q21
     let q23 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q22
     let q24 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q23
     let q25 : ℝ := Nat.cast (Param.r u)
     let q26 := q25 ^ 100
     let q27 := log q26
     let q28 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q27
     let q29 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q28
     let q30 := log q25
     have q31 := HeckeWeil.Money.payLeaf 0 841348152212020350913193716875046902824959999999999999999999999999999999999999999999999999999999992502241806747359440801982872696332020785086464000 q30
     let q32 := log (q26 ^ 2000)
     let q33 := q26 ^ 900
     let q34 := log q33
     let q35 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q34
     let q36 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q32 + q35
     have q37 := HeckeWeil.Money.payRight _ _ _ q29 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q31)
     let q38 := q26 ^ 111
     let q39 := log q38
     let q40 : ℝ := Nat.cast (Nat.card ι)
     let q41 := q40 * q38
     let q42 := log q41
     let q43 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q42
     let q44 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q39 + q43
     let q45 := log q40
     let q46 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q45
     let q47 := q33 * q41
     let q48 := log q47
     let q49 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q20)
     let q50 := HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q49
     let q51 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q48 + q50
     let q52 := q46 + q51
     let q53 := q44 + q52
     let q54 := log q21
     let q55 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q54
     let q56 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55
     let q57 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q20)
     let q58 := q25 ^ 10000
     let q59 := log q58
     let q60 := q57 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q59 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q61 := q56 + q60
     let q62 := q53 + q61
     have q63 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q37)
     let q64 := HeckeWeil.Money.scale 0 q30
     let q65 := q64 + q36
     let q66 := HeckeWeil.Money.scale 841348152212020350913193716875046902824959999999999999999999999999999999999999999999999999999999992502241806747359440801982872696332020785086464000 q30 + q36
     let q67 := q29 + q66
     let q68 := q24 + q67
     have q69 := HeckeWeil.Money.payScale 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 100 (q24 + (q29 + q65) + q62) (q68 + q62) q30 q63
     have q70 := HeckeWeil.Money.payRight _ _ _ q24 _ (@HeckeWeil.Money.payLeft 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 q29 _ q65 q27
       (@HeckeWeil.Money.payRight 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 q28 _ _ q27
       (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 q27)))
     have q71 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q25 100)
     have q72 := HeckeWeil.Money.payLe _ _ _ _ _ _ q69 (HeckeWeil.Money.payLeft _ _ _ q62 _ q70) q71
     have q73 := HeckeWeil.Money.payLeaf 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q27
     have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q73
     have q75 := HeckeWeil.Money.payRight _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q74)
     let q76 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (log 1) + HeckeWeil.Money.scale 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 q27
     have q77 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2000 (q24 + (q76 + q65) + q62)
       (q24 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (log 1) + HeckeWeil.Money.scale 25427599868167126682300667540338879601049599999999999999999999999999999999999999999999999999999999773399401014841833858009371147516040547286384640 q27 + q65) + q62) q27
       (HeckeWeil.Money.payLeft _ _ _ q62 _ q75)
     have q78 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q36 _ q64 q32
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q35 q32
       (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q32)))
     have q79 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q78)
     have q80 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q26 2000)
     have q81 := HeckeWeil.Money.stepLL _ _ _ q72 (HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q79 q80)
     have q82 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q34
     let q83 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q32
     have q84 := HeckeWeil.Money.payRight _ _ _ q64 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q82)
     have q85 := HeckeWeil.Money.payRight _ _ _ q24 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q84)
     let q86 := HeckeWeil.Money.scale 0 q34
     let q87 := q83 + q86
     let q88 := q64 + q87
     have q89 := HeckeWeil.Money.payLeaf 8413481522120203509131937168750469028249599999999999999999999999999999999999999999999999999999999925022418067473594408019828726963320207850864640 7656353255721115427925928667214784757759999999999999999999999999999999999999999999999999999999999931769642326315707752495294089248724152745984000 q27
     have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q89
     have q91 := HeckeWeil.Money.payRight _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q90)
     let q92 := q24 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (log 1) + HeckeWeil.Money.scale 16069834777841318937057865835965253786009599999999999999999999999999999999999999999999999999999999856792060393789302160515122816212044360596848640 q27 + q88)
     have q93 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 900 (q24 + (q76 + q88) + q62) (q92 + q62) q27
       (HeckeWeil.Money.payLeft _ _ _ q62 _ q91)
     have q94 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q26 900)
     have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q85) q93 q94
     have q96 := HeckeWeil.Money.payLeft _ _ _ q61 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q44 q52 q39
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q43 q39
       (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q39)))
     have q97 := HeckeWeil.Money.payRight _ _ _ q24 _ (@HeckeWeil.Money.payLeft 944283568205604236110864535623156786790399999999999999999999999999999999999999999999999999999999991584922553578937289474419604340675978838671360 _ q29 q88 q27
       (@HeckeWeil.Money.payRight 944283568205604236110864535623156786790399999999999999999999999999999999999999999999999999999999991584922553578937289474419604340675978838671360 _ q28 _ q27
       (@HeckeWeil.Money.payLeaf 16069834777841318937057865835965253786009599999999999999999999999999999999999999999999999999999999856792060393789302160515122816212044360596848640 944283568205604236110864535623156786790399999999999999999999999999999999999999999999999999999999991584922553578937289474419604340675978838671360 q27)))
     let q98 := HeckeWeil.Money.scale 0 q39
     let q99 := q98 + q43
     let q100 := q99 + q52
     let q101 := q100 + q61
     let q102 := q24 + (q29 + q88)
     have q103 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 111 (q92 + q101) (q102 + q101) q27
       (HeckeWeil.Money.payLeft _ _ _ q101 _ q97)
     have q104 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q26 111)
     have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q92 _ q96) q103 q104
     have q106 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q59
     have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q106
     have q108 := HeckeWeil.Money.payRight _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q107)
     have q109 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q108)
     have q110 := HeckeWeil.Money.payRight _ _ _ q24 _
       (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q88 _ q29 q30
       (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q64 _ q87 q30
       (@HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q30)))
     let q111 := HeckeWeil.Money.scale 0 q59
     let q112 := q57 + (q111 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q113 := q100 + (q56 + q112)
     let q114 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 q30
     let q115 := q114 + q87
     let q116 := q29 + q115
     let q117 := q24 + q116 + q113
     have q118 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 10000 (q102 + q113) q117 q30
       (HeckeWeil.Money.payLeft _ _ _ q113 _ q110)
     have q119 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q25 10000)
     have q120 := HeckeWeil.Money.stepLL _ _ _ q105 (HeckeWeil.Money.payLe _ _ _ _ _ _ q109 q118 q119)
     have q121 := HeckeWeil.Money.stepLL _ _ _ q81 (HeckeWeil.Money.stepLL _ _ _ q95 q120)
     have q122 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q122
     have q124 := HeckeWeil.Money.payLeft _ _ _ q116 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q123)
     let q125 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q23
     let q126 := q125 + q116
     let q127 := q126 + q113
     have q128 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q127 q117 1
       (HeckeWeil.Money.payLeft _ _ _ q113 _ q124)
     have q129 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q129
     have q131 := HeckeWeil.Money.payLeft _ _ _ q116 _ (HeckeWeil.Money.payLeft _ _ _ q23 _ q130)
     have q132 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q127 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q23 + q116 + q113)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q113 _ q131)
     have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q132 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q134 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q135 := HeckeWeil.Money.payRight _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q134)
     have q136 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q135)
     have q137 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q131) (HeckeWeil.Money.payRight _ _ _ q126 _ q136) (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have q138 := HeckeWeil.Money.payRight _ _ _ q125 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q29 _ q115 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q28 _
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     let q139 := q111 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q140 := q56 + (q57 + q139)
     have q141 := HeckeWeil.Money.payLeft _ _ _ (q100 + q140) _ q138
     have q142 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q141 (HeckeWeil.Money.flipEq _ _ log_one)
     have q143 := HeckeWeil.Money.payRight _ _ _ q99 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q51 q46 q48
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q50 q48
       (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q48)))
     let q144 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q28
     have q145 := HeckeWeil.Money.payRight _ _ _ (q125 + (q144 + q115)) _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q143)
     let q146 := HeckeWeil.Money.scale 0 q48
     let q147 := q146 + q50
     have q148 := HeckeWeil.Money.payLeft _ _ _ (q99 + (q46 + q147) + q140) _
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q125 q34
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q115 _ q144 q34
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q87 _ q114 q34 (HeckeWeil.Money.payRight _ _ _ q83 _ q82))))
     have q149 := HeckeWeil.Money.payLeft _ _ _ (q46 + q147) _
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q43 _ q98 q42
       (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q42))
     let q150 := q144 + (q114 + (q83 + q35))
     let q151 := q125 + q150
     have q152 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q149)
     have q153 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q25) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have q154 := HeckeWeil.Money.NormLemma.tr _ _ _ q153 (HeckeWeil.Money.NormLemma.rpnat q25 99)
     have q155 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q25 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q154
     have q156 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q155 (HeckeWeil.Money.NormLemma.qp_nat 110)
     have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ q156 (HeckeWeil.Money.NormLemma.rpnat q26 110)
     let q158 := Param.X u ^ 100
     have q159 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q158 (Nat.cast (OfNat.ofNat (nat_lit 111)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 111) q157
     have q160 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q158 (Nat.cast (OfNat.ofNat (nat_lit 900)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 900) (@HeckeWeil.Money.NormLemma.tr _ _ q33
       (@HeckeWeil.Money.NormLemma.co₂ _ q158 q26 _ _ q155 (@HeckeWeil.Money.NormLemma.qp_nat 899)) (@HeckeWeil.Money.NormLemma.rpnat q26 899))
     have q161 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q40) q160
     have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ q161 (HeckeWeil.Money.NormLemma.ticomm q40 q33)
     have q163 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q159 q162
     have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ q163 (@HeckeWeil.Money.NormLemma.tr _ _ q47 (@HeckeWeil.Money.NormLemma.ticomm q38 _) (@HeckeWeil.Money.NormLemma.tiass q33 q40 q38))
     have q165 := HeckeWeil.Money.Translate.rpowN (Param.P u) Param.A
     have q166 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q158 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q165 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q158 q26 _ _ q155
       (@HeckeWeil.Money.NormLemma.qp_nat 1999)) (@HeckeWeil.Money.NormLemma.rpnat q26 1999))
     have q171 := HeckeWeil.Money.payLeft _ _ _ q140 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q99 q45
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q46 _ q147 q45
       (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q45)))
     let q172 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q45
     have q173 := HeckeWeil.Money.payLeft _ _ _ (q172 + q147) _
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q98 _ q43 q39
       (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q39))
     have q174 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q173)
     have q175 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q151 _ q171) q174
     have q181 := fun (q176 : 0 < q47) (q177 : 0 ≤ q33) => have q180 := (fun (q178 : q41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q177 q178) q176 :); (HeckeWeil.Money.refuteLe _ _ q180 :)
     have q186 := HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q21
     have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q186
     have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q187
     let q189 := q44 + (q172 + q147)
     have q190 := HeckeWeil.Money.payLeft _ _ _ (q189 + q140) _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q188)
     have q191 := HeckeWeil.Money.payRight _ _ _ q44 _
       (@HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q147 _ q172 q49
       (@HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q50 _ q146 q49
       (@HeckeWeil.Money.payLeaf 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q49)))
     let q192 := HeckeWeil.Money.scale 0 q21
     let q193 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
       (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192) + q150
     have q194 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q140 _ q191)
     have q195 := HeckeWeil.Money.NormLemma.ticomm q20 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q196 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q197 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q195 q196)
     let q198 := q44 + (q172 + (q146 + HeckeWeil.Money.scale 1512555120963571470094700130034209699921919999999999999999999999999999999999999999999999999999999986520713784021036487104070321187136838175817728000 q49))
     have q199 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log q20) + q139) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q199)
     have q201 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q200)
     have q202 := HeckeWeil.Money.payRight _ _ _ q198 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q56 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q57 q139 _
       (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
     have q203 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q201 (HeckeWeil.Money.payRight _ _ _ q193 _ q202)
     have q204 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q54
     have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q204
     have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log q20) + q139) _ q205
     have q207 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q206)
     have q216 := fun (q208 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q209 : HeckeWeil.Money.scale 10000 (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q211 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q208 :);
       have q212 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q209 :); have q215 := (fun (q210 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q213 := (HeckeWeil.Money.stepTL _ _ _ q212
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q210) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q211 q213) :) :); (HeckeWeil.Money.refuteLe _ _ q215 :)
     have q217 := HeckeWeil.Money.protectCut _ q216 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q218 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q220 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q219
     have q221 := HeckeWeil.Money.NormLemma.tr _ _ _ q220 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q222 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q221
     have q223 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q222) (HeckeWeil.Money.NormLemma.rr q20)
     have q224 := HeckeWeil.Money.Translate.yes _ _ q223 (Param.t_big u)
     have q225 := HeckeWeil.Money.DB.mulPP _ _ q217 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q224)
     have q226 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q225)
     have q227 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q190 q194 q197) (HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q207 q226)
     have q228 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q228)
     let q230 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q54
     let q231 := q198 + (q230 + (HeckeWeil.Money.scale 0 (log q20) + q139))
     have q232 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q229)
     let q233 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192
     let q234 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q233 + q150 + q231
     have q235 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q234 (q193 + q231) (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q232
     have q236 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
     have q237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q236
     have q238 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q237)
     let q239 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q233
     let q240 := q239 + q150
     have q241 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q234 (q240 + q231) 1
       (HeckeWeil.Money.payLeft _ _ _ q231 _ q238)
     have q242 := HeckeWeil.Money.payLt _ _ _ _ _ _ q235 q241 HeckeWeil.Money.LogConst.upper
     have q243 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log q20)) _ (HeckeWeil.Money.payRight _ _ _ q111 _ q134)
     have q244 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q243)
     have q245 := HeckeWeil.Money.payRight _ _ _ q198 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q112 q230 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q57 _ _
       (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
     have q246 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q240 _ q244) (HeckeWeil.Money.payRight _ _ _ q240 _ q245) (@HeckeWeil.Money.DB.logPosLe _ q20 (@exp_pos _) q224)
     have q247 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600000 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q30
     have q248 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ (q83 + q35) _ q247)
     let q249 := q230 + q112
     let q250 := q189 + q249
     have q251 := HeckeWeil.Money.payLeft _ _ _ q250 _ (HeckeWeil.Money.payRight _ _ _ q239 _ q248)
     have q252 := HeckeWeil.Money.DB.rpPos _ q20 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q253 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q20)
     have q254 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q253
     have q255 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q254
     have q256 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q25) q255
     have q257 := HeckeWeil.Money.Translate.yes _ _ q256 (Param.r_eq u)
     have q258 := HeckeWeil.Money.DB.logPosLe _ _ q252 (HeckeWeil.Money.flipEq _ _ q257)
     have q259 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 _ _ q240 q49
       (@HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908864000 q189 q198 _ q49 q191)) q251 q258
     have q260 := HeckeWeil.Money.stepTL _ _ _ q242 (HeckeWeil.Money.stepLL _ _ _ q246 q259)
     have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 841348152212020350913193716875046902824959999999999999999999999999999999999999999999999999999999992502241806747359440801982872696332020785086464000 q30) _
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q83 q35 q32
       (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q32))
     have q262 := HeckeWeil.Money.payRight _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q261)
     have q263 := HeckeWeil.Money.payRight _ _ _ q172 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q146 _ q50 q48
       (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q48))
     have q264 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q263)
     let q265 := q144 + q66
     have q266 := HeckeWeil.Money.payRight _ _ _ (q239 + q265) _ q264
     have q271 := fun (q267 : 0 < q38) => have q270 := (fun (q268 : q26 ≤ 0) => have q269 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q26 55) q268 :); (HeckeWeil.Money.absurdLe _ _ q269 q267 :) :);
       (HeckeWeil.Money.refuteLe _ _ q270 :)
     have q277 := fun (q272 : 0 < q41) (q273 : 0 ≤ q40) => have q276 := (fun (q274 : q38 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q273 q274) q272 :); (HeckeWeil.Money.refuteLe _ _ q276 :)
     have q278 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q40)
     have q282 := HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908862267 q21
     have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q282
     have q284 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q283
     have q285 := HeckeWeil.Money.payLeft _ _ _ (q44 + (q172 + q51) + q249) _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q284)
     have q286 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908862267 _) q285 q225
     have q287 := HeckeWeil.Money.payLeft _ _ _ q249 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q52 _ q44 q45
       (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q46 q172 q51 q45
       (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q45)))
     let q288 := HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908862267 q21
     let q289 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q288) + q265
     have q290 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q291 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q290)
     let q292 := q53 + q249
     have q293 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q291)
     let q294 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
       (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q288) + q265
     have q295 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q289 + q292) (q294 + q292) (log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q293
     have q296 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q295
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q292 _ q294 q59
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q249 _ q53 q59
       (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q112 q60 q230 q59
       (HeckeWeil.Money.payRight _ _ _ q57 _ q107))))
     have q297 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q58) 1
     have q303 := fun (q298 : 0 < q41) (q299 : 0 ≤ q38) => have q302 := (fun (q300 : q40 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q300 q299) q298 :); (HeckeWeil.Money.refuteLe _ _ q302 :)
     have q304 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q26 55) (HeckeWeil.Money.DB.evenNN q25 50)
     let q306 : ℝ := Nat.cast (Param.d u)
     let q307 := q306 + 1
     let q312 := HeckeWeil.Money.scale 2 q58
     let q313 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 q40
     have q314 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payLeaf 0 1 q307)
     have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q306) _ q314
     have q316 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q307 + q312) _ (HeckeWeil.Money.payLeaf 2 1 q306)
     have q317 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q40) _ (HeckeWeil.Money.payLeaf 1 1 1)
     have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q306 + (HeckeWeil.Money.scale 0 q307 + q312)) _ q317
     have q319 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q313 _ q316) q318
     have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q307) _ (HeckeWeil.Money.payLeaf 2 2 q58)
     have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q306) _ q321
     have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 1 q40) _ q322
     have q325 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q306 + (HeckeWeil.Money.scale 0 q307 + HeckeWeil.Money.scale 4 q58)) _ q317
     have q326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q307 + HeckeWeil.Money.scale 4 q58) _ (HeckeWeil.Money.payLeaf 1 1 q306)
     have q328 := HeckeWeil.Money.payScale 1 2 (q313 + (HeckeWeil.Money.scale 2 q306 + (HeckeWeil.Money.scale 0 q307 + q312))) (q313 + (HeckeWeil.Money.scale 2 q306 + (HeckeWeil.Money.scale 0 q307 + HeckeWeil.Money.scale 4 q58))) q58
       (@HeckeWeil.Money.payRight 2 _ _ q313 q58 (@HeckeWeil.Money.payRight 2 _ _ _ q58 q321))
     have q329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 1 1 q40)
     have q330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q306 + (HeckeWeil.Money.scale 0 q307 + q312)) _ q329
     have q334 := fun (q305 : q307 = q307) (q308 : q306 = q58) (q309 : 1 ≤ q306) (q310 : q40 ≤ q307) => have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q313 _ q315) q319
       (HeckeWeil.Money.weakenEq _ _ q305) :); have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q306 (@HeckeWeil.Money.payLeft 2 _ _ _ q306 (@HeckeWeil.Money.payLeaf 1 2 q306))) q323
       (HeckeWeil.Money.weakenEq _ _ q308) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q325 (HeckeWeil.Money.payRight _ _ _ q313 _ q326) q309 :); have q333 := (fun (q311 : q312 < q40) => have q331 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q328 q330 q311) (@HeckeWeil.Money.payLe 1 _ _ _ q40 q307 q330 (HeckeWeil.Money.payRight _ _ _ q313 _ q315) q310) :); have q332 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q320 q324) (HeckeWeil.Money.stepLT _ _ _ q327 q331) :); (HeckeWeil.Money.crash _ q332 :) :); (HeckeWeil.Money.refuteLt _ _ q333 :)
     have q335 := HeckeWeil.Money.Translate.rpowN (Param.X u) 10000
     have q336 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q25) (HeckeWeil.Money.NormLemma.qp_nat 9999)
     have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ q336 (HeckeWeil.Money.NormLemma.rpnat q25 9999)
     have q338 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q25 (Nat.cast (OfNat.ofNat (nat_lit 10000)))) _ q335 q337
     have q339 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q306) q338
     have q340 := HeckeWeil.Money.Translate.yes _ _ q339 (Param.d_real u)
     have q341 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q306)
     have q342 := HeckeWeil.Money.stepTL _ _ _ q252 (HeckeWeil.Money.flipEq _ _ q257)
     have q343 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 10000 q342) (HeckeWeil.Money.flipEq _ _ q340)
     have q344 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 (HeckeWeil.Money.NormLemma.rr q306) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q345 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd (Param.d u) 1) q344
     have q346 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q40) q345
     have q347 := HeckeWeil.Money.protectCut _ q334 (HeckeWeil.Money.NormLemma.rr q307) q340 (HeckeWeil.Money.Translate.unitP _ q341 q343) (HeckeWeil.Money.Translate.yes _ _ q346 small)
     let q350 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q288
     have q351 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
     have q352 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q351
     have q353 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q350 _ q352)
     let q354 := q53 + (q230 + q60)
     have q355 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q54 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q53 q54
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q230 q60 q54 q205))) (HeckeWeil.Money.payLeft _ _ _ q354 _ q353)
     have q356 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q357 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q356)
     have q358 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q357)
     let q359 := q294 + q354
     have q360 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q359
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q350 + q265 + q354) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q358
     have q361 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q355 (HeckeWeil.Money.payNeg _ _ _ _ q360)
     let q362 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q350 + q265
     let q363 := q53 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q55 + q60)
     have q364 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q362 + q363) q359 (q54 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) q361
     have q365 := HeckeWeil.Money.payLeaf 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993260356892010518243552035160593568419087908862267 1733 q21
     have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q365
     have q367 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q366
     have q368 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payLeft _ _ _ q265 _ q367)
     have q369 := HeckeWeil.Money.payLe _ _ _ _ _ _ q364 q368 (@HeckeWeil.Money.Bridge.tangent _ q21 q54 (@HeckeWeil.Money.Bridge.right q21) 128 q225)
     have q370 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
     have q371 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q370)
     let q372 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
       (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q22)
     have q373 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payRight _ _ _ q372 _ q371)
     have q374 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))
     have q375 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q374)
     have q376 := HeckeWeil.Money.payLeft _ _ _ q363 _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q375)
     have q377 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q372 + q67 + q363) (q68 + q363) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q376
     have q378 := HeckeWeil.Money.payRight _ _ _ q68 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q61 q53 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q56 q60 _
       (HeckeWeil.Money.payLeft _ _ _ q55 _ q199)))
     have q379 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q394 := HeckeWeil.Money.scale 1575663600 q21
     let q395 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q394
     let q396 := HeckeWeil.Money.scale 6931 1 + q395
     let q397 := HeckeWeil.Money.scale 35448000 q27
     let q398 := HeckeWeil.Money.scale 17724 q32
     have q399 := HeckeWeil.Money.payLeft _ _ _ q398 _ (HeckeWeil.Money.payLeaf 0 1752903600 q30)
     have q400 := HeckeWeil.Money.payRight _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q397 _ q399)
     let q401 := HeckeWeil.Money.scale 17724 q34
     let q402 := HeckeWeil.Money.scale 17724 q42
     let q403 := HeckeWeil.Money.scale 17724 q39 + q402
     let q404 := q401 + q403
     let q405 := HeckeWeil.Money.scale 17724 q48
     let q406 := HeckeWeil.Money.scale 17724 q45 + q405
     let q407 := HeckeWeil.Money.scale 1575663600 q49
     let q408 := q406 + (q407 + HeckeWeil.Money.scale 17724 q59)
     let q409 := q404 + q408
     let q410 := q64 + q398
     let q411 := q397 + (HeckeWeil.Money.scale 1752903600 q30 + q398)
     have q412 := HeckeWeil.Money.payScale 17529036 100 (q396 + (q397 + q410) + q409) (q396 + q411 + q409) q30 (HeckeWeil.Money.payLeft _ _ _ q409 _ q400)
     have q413 := HeckeWeil.Money.payLeft _ _ _ q409 _ (@HeckeWeil.Money.payRight 17529036 _ _ q396 q27 (@HeckeWeil.Money.payLeft 17529036 q397 _ q410 q27 (@HeckeWeil.Money.payLeaf 35448000 17529036 q27)))
     have q415 := HeckeWeil.Money.payLeft _ _ _ q409 _ (@HeckeWeil.Money.payRight 35448000 _ _ q396 q27 (@HeckeWeil.Money.payLeft 35448000 _ _ q410 q27 (@HeckeWeil.Money.payLeaf 17529036 35448000 q27)))
     have q416 := HeckeWeil.Money.payScale 17724 2000 (q396 + (HeckeWeil.Money.scale 17529036 q27 + q410) + q409) (q396 + (HeckeWeil.Money.scale 52977036 q27 + q410) + q409) q27 q415
     have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17529036 q27) _ (@HeckeWeil.Money.payRight 17724 q398 _ q64 q32 (@HeckeWeil.Money.payLeaf 17724 17724 q32))
     have q418 := HeckeWeil.Money.payLeft _ _ _ q409 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q417)
     let q420 := HeckeWeil.Money.scale 35448 q32
     let q421 := q64 + q420
     let q422 := q396 + (HeckeWeil.Money.scale 17529036 q27 + q421)
     have q423 := HeckeWeil.Money.payRight _ _ _ q422 _ (@HeckeWeil.Money.payLeft 17724 _ q404 q408 q34 (@HeckeWeil.Money.payLeft 17724 q86 q401 q403 q34 (@HeckeWeil.Money.payLeaf 0 17724 q34)))
     let q424 := q86 + q403 + q408
     have q425 := HeckeWeil.Money.payLeft _ _ _ q424 _ (@HeckeWeil.Money.payRight 15951600 _ _ q396 q27 (@HeckeWeil.Money.payLeft 15951600 _ _ q421 q27 (@HeckeWeil.Money.payLeaf 17529036 15951600 q27)))
     let q426 := q396 + (HeckeWeil.Money.scale 33480636 q27 + q421)
     have q427 := HeckeWeil.Money.payScale 17724 900 (q422 + q424) (q426 + q424) q27 q425
     have q430 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payRight 17724 _ q403 q86 q39 (@HeckeWeil.Money.payLeft 17724 q98 _ q402 q39 (@HeckeWeil.Money.payLeaf 0 17724 q39)))
     let q431 := q98 + q402
     let q432 := q86 + q431
     let q433 := q432 + q408
     have q434 := HeckeWeil.Money.payLeft _ _ _ q433 _ (@HeckeWeil.Money.payRight 1967364 _ _ q396 q27 (@HeckeWeil.Money.payLeft 1967364 _ q397 q421 q27 (@HeckeWeil.Money.payLeaf 33480636 1967364 q27)))
     let q435 := q396 + (q397 + q421)
     have q436 := HeckeWeil.Money.payScale 17724 111 (q426 + q433) (q435 + q433) q27 q434
     have q438 := HeckeWeil.Money.payRight _ _ _ q432 _ (@HeckeWeil.Money.payRight 17724 _ _ q406 q59 (@HeckeWeil.Money.payRight 17724 q111 _ q407 q59 (@HeckeWeil.Money.payLeaf 0 17724 q59)))
     have q439 := HeckeWeil.Money.payRight _ _ _ q396 _ (@HeckeWeil.Money.payRight 177240000 q421 _ q397 q30 (@HeckeWeil.Money.payLeft 177240000 q64 _ q420 q30 (@HeckeWeil.Money.payLeaf 0 177240000 q30)))
     let q440 := q407 + q111
     let q441 := q406 + q440
     let q442 := q432 + q441
     let q443 := q397 + (HeckeWeil.Money.scale 177240000 q30 + q420)
     let q444 := q396 + q443
     have q445 := HeckeWeil.Money.payScale 17724 10000 (q435 + q442) (q444 + q442) q30 (HeckeWeil.Money.payLeft _ _ _ q442 _ q439)
     have q447 := HeckeWeil.Money.payRight _ _ _ q432 _ (@HeckeWeil.Money.payLeft 17724 _ q406 q440 q48 (@HeckeWeil.Money.payRight 17724 q146 q405 _ q48 (@HeckeWeil.Money.payLeaf 0 17724 q48)))
     have q448 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payLeaf 0 17724 q34)
     have q449 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 q45 + q146 + q440) _ q448
     have q450 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 q45 + q146 + q440) _ (@HeckeWeil.Money.payRight 17724 q431 _ q401 q42 (@HeckeWeil.Money.payRight 17724 q402 _ q98 q42 (@HeckeWeil.Money.payLeaf 17724 17724 q42)))
     have q451 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q444 _ q449) (HeckeWeil.Money.payRight _ _ _ q444 _ q450)
     have q453 := HeckeWeil.Money.payRight _ _ _ (q401 + q431) _ (@HeckeWeil.Money.payLeft 17724 _ _ q440 q45 (@HeckeWeil.Money.payLeft 17724 _ _ q146 q45 (@HeckeWeil.Money.payLeaf 17724 17724 q45)))
     have q454 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payLeft 17724 q98 _ q402 q39 (@HeckeWeil.Money.payLeaf 0 17724 q39))
     let q455 := HeckeWeil.Money.scale 35448 q45 + q146
     let q456 := q455 + q440
     have q457 := HeckeWeil.Money.payRight _ _ _ q444 _ (HeckeWeil.Money.payLeft _ _ _ q456 _ q454)
     have q458 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q444 _ q453) q457
     have q461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1575663600 q21)
     have q462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q461
     let q463 := q404 + q456
     have q464 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q462)
     have q465 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payRight 1575663600 q440 _ q455 q49 (@HeckeWeil.Money.payLeft 1575663600 q407 _ q111 q49 (@HeckeWeil.Money.payLeaf 1575663600 1575663600 q49)))
     let q466 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192
     let q467 := HeckeWeil.Money.scale 6931 1 + q466 + q443
     let q469 := q404 + (q455 + (HeckeWeil.Money.scale 3151327200 q49 + q111))
     have q470 := HeckeWeil.Money.payLeft _ _ _ q466 _ (HeckeWeil.Money.payLeaf 0 6931 1)
     have q471 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q470)
     let q472 := HeckeWeil.Money.scale 0 1 + q466 + q443 + q469
     have q473 := HeckeWeil.Money.payScale 1 6931 q472 (q467 + q469) 1 q471
     have q474 := HeckeWeil.Money.payLeaf 27724 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q475 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q474)
     have q476 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q475)
     let q477 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q192)
     have q478 := HeckeWeil.Money.payScale 1 10000 q472 (q477 + q443 + q469) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q476
     have q479 := HeckeWeil.Money.payRight _ _ _ q477 _ (@HeckeWeil.Money.payRight 1575663600 _ _ q397 q30 (@HeckeWeil.Money.payLeft 1575663600 _ _ q420 q30 (@HeckeWeil.Money.payLeaf 177240000 1575663600 q30)))
     have q482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1752903600 q30) _ (HeckeWeil.Money.payLeaf 17724 17724 q32)
     have q483 := HeckeWeil.Money.payRight _ _ _ q477 _ (HeckeWeil.Money.payRight _ _ _ q397 _ q482)
     have q484 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payLeft 17724 q455 _ q440 q48 (@HeckeWeil.Money.payRight 17724 q146 q405 _ q48 (@HeckeWeil.Money.payLeaf 0 17724 q48)))
     have q485 := HeckeWeil.Money.payRight _ _ _ (q477 + q411) _ q484
     have q487 := HeckeWeil.Money.payLeft _ _ _ (q404 + (HeckeWeil.Money.scale 35448 q45 + q405 + q440)) _ (@HeckeWeil.Money.payLeft 1575663600 q477 _ q411 q21 (@HeckeWeil.Money.payRight 1575663600 _ _ _ q21
       (@HeckeWeil.Money.payRight 1575663600 q192 q394 _ q21 (HeckeWeil.Money.payLeaf 0 1575663600 q21))))
     have q489 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payLeft 17724 q406 _ q440 q45 (@HeckeWeil.Money.payLeft 17724 _ _ q405 q45 (@HeckeWeil.Money.payLeaf 17724 17724 q45)))
     let q490 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q394) + q411
     have q491 := HeckeWeil.Money.payLeaf 37724 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q491)
     let q493 := q404 + q441
     have q494 := HeckeWeil.Money.payLeft _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q492)
     let q495 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q394) + q411
     have q496 := HeckeWeil.Money.payScale 17724 1 (q490 + q493) (q495 + q493) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q494
     have q497 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payRight 17724 q440 _ q406 q59 (@HeckeWeil.Money.payRight 17724 q111 _ q407 q59 (@HeckeWeil.Money.payLeaf 0 17724 q59)))
     have q498 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q496 (HeckeWeil.Money.payRight _ _ _ q495 _ q497)
     have q500 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q501 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q500)
     have q502 := HeckeWeil.Money.payLeft _ _ _ q409 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q501)
     have q503 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q395 + q411 + q409) (q495 + q409) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q502
     have q509 := fun (q380 : q27 = HeckeWeil.Money.scale 100 q30) (q381 : q32 = HeckeWeil.Money.scale 2000 q27) (q382 : q34 = HeckeWeil.Money.scale 900 q27) (q383 : q39 = HeckeWeil.Money.scale 111 q27)
       (q384 : q59 = HeckeWeil.Money.scale 10000 q30) (q385 : q48 = q34 + q42) (q386 : q42 = q45 + q39) (q387 : q49 = q21) (q388 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q389 : q49 ≤ q30) (q390 : q32 < q48) (q391 : 0 < q21) (q392 : q45 ≤ HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q59) => have q414 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q412 q413
       (HeckeWeil.Money.flipEq _ _ q380) :); have q419 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q418 (HeckeWeil.Money.flipEq _ _ q381) :); have q428 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q427 (HeckeWeil.Money.weakenEq _ _ q382) :);
       have q429 := (HeckeWeil.Money.stepLL _ _ _ q414 (HeckeWeil.Money.stepLL _ _ _ q419 q428) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q426 _ q430) q436 (HeckeWeil.Money.weakenEq _ _ q383) :);
       have q446 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q435 _ q438) q445 (HeckeWeil.Money.weakenEq _ _ q384) :); have q452 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q444 _ q447) q451 (@HeckeWeil.Money.weakenEq q48 _ q385) :); have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q444 _ q450) q458 (@HeckeWeil.Money.weakenEq q42 _ q386) :);
       have q460 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q437 q446) (HeckeWeil.Money.stepLL _ _ _ q452 q459) :); have q468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q464 (HeckeWeil.Money.payRight _ _ _ q467 _ q465)
       (HeckeWeil.Money.flipEq _ _ q387) :); have q480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1575663600 q463 q469 _ q49 q465) (HeckeWeil.Money.payLeft _ _ _ q463 _ q479) q389 :);
       have q481 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q473 q478 q388) q480 :); have q486 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q463 _ q483) q485 q390 :);
       have q488 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1575663600 _) q487 q391 :); have q499 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q490 _ q489) q498 q392 :); have q508 := (fun
       (q393 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q504 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q503 (@HeckeWeil.Money.payLeft 6931 _ _ q409 _ (@HeckeWeil.Money.payLeft 6931 _ q396 q411 _
       (@HeckeWeil.Money.payLeft 6931 _ _ q395 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q393 :); have q505 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q486 q488) (HeckeWeil.Money.stepLT _ _ _ q499 q504) :);
       have q506 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q468 q481) q505 :); have q507 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q429 q460) q506 :); (HeckeWeil.Money.crash _ q507 :) :);
       (HeckeWeil.Money.refuteLt _ _ q508 :)
     have q517 := fun (q19 : (¬Param.P u ^ 111 * (Nat.cast (Nat.card ι) * Param.P u ^ 900) ≤ Param.P u ^ Param.A :)) => have q167 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q164 q166) q19 :);
       have q168 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q26 1000) (HeckeWeil.Money.refuteLe _ _ q167) :); have q169 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q168) :);
       have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q148 q152) q169 :); have q182 := (HeckeWeil.Money.protectCut _ q181 q168 (HeckeWeil.Money.DB.evenNN q26 450) :);
       have q183 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q182) :); have q184 := (HeckeWeil.Money.stepLL _ _ _ q170 (HeckeWeil.Money.payLe _ _ _ _ _ _ q152 q175 q183) :); have q185 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q133 q137) (HeckeWeil.Money.stepLL _ _ _ q142 q184) :); have q279 := (HeckeWeil.Money.protectCut _ q271 (HeckeWeil.Money.protectCut _ q277 q182 q278) :); have q280 := (HeckeWeil.Money.DB.logPosLt _ _
       (HeckeWeil.Money.DB.evenPos _ 2000 q279) (HeckeWeil.Money.refuteLe _ _ q167) :); have q281 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q262) q266 q280 :);
       have q348 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q40) _ q312 _ q297 (HeckeWeil.Money.protectCut _ q303 q182 q304) q347 :); have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q289 _ q287) q296 q348 :); have q510 := (HeckeWeil.Money.protectCut _ q509 (HeckeWeil.Money.DB.powLog q25 100) (HeckeWeil.Money.DB.powLog q26 2000) (HeckeWeil.Money.DB.powLog q26 900)
       (HeckeWeil.Money.DB.powLog q26 111) (HeckeWeil.Money.DB.powLog q25 10000) (HeckeWeil.Money.DB.mulLogP _ _ q168) (HeckeWeil.Money.DB.mulLogP _ _ q182)
       (HeckeWeil.Money.DB.rpLog _ _ _ q195 q196) HeckeWeil.Money.LogConst.lower q258 q280 q225 q348 :); have q511 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q379 2) HeckeWeil.Money.DB.onePos q510 :); have q512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 q378) q511 :);
       have q513 := (HeckeWeil.Money.stepLL _ _ _ q349 (HeckeWeil.Money.stepLL _ _ _ q369 q512) :); have q514 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q281 q286) q513 :); have q515 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q227 q260) q514 :); have q516 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q121 q185) q515 :); (HeckeWeil.Money.crash _ q516 :)
     have q518 := Eq.mpr (id q17) (Eq.mpr (id q18) (Classical.byContradiction q517))
     have q519 := le_trans q12 (Eq.mpr (id q14) (Eq.mpr (id q16) q518))
     exact Eq.mpr (id q2) (Eq.mpr (id q4) q519))

end OAI.NumberTheory.ShaFiniteness.Spec
