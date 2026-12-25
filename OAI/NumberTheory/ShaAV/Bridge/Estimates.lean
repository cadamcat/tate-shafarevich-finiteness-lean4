-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Bridge.Protect
public import OAI.NumberTheory.ShaAV.Bridge.Branch
public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
import OAI.NumberTheory.ShaFiniteness.Spec.Events
import OAI.NumberTheory.ShaFiniteness.Spec.Light
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Involvement cost and event probabilities

Adapted from `ShaFiniteness.Spec.{Light,Events}`. For the cost
bound it suffices to pay using the fields of horizontal points of
the terms used by **one** switch. For probabilities, no independence
is needed; ordinary success is very frequent both horizontally and
across branches, and intersection with a horizontal switch event
still has large enough mass.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Real
open scoped BigOperators

attribute [local instance] pads

variable {u : ParamV} {K : Amb} [NumberField K]

section Light

open scoped Classical
variable {F L : Amb} [NumberField F] [NumberField L] {q : Nat.Primes}
variable {X : Type*} [AddCommGroup X] {A : GAction F X} {θ : ℂ}

set_option maxHeartbeats 4000000 in
lemma Term.pay (t : Term A) (le : F ≤ K) (h : t.T.Defined L t.hor)
    (r : Ready u K θ L) (hq : Unram F q)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    diffLog K q ≤ u.P ^ 111 * localDiff L e := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4
   have qq1 := @movement _ _ _ qqi1 _ _ _ _ _ _ _ qqi2 le hq (@Ready.le _ _ qqi1 _ _ qqi3 r) h _ hi hne
   have qq3 := @IntermediateField.charZero _ ℂ _ Complex.instField DivisionRing.toRatAlgebra K Rat.instCharZero
   have qq14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq15 := log (Nat.cast q.val)
   let qq16 := localDiff L e
   let qq17 := log (ParamV.P u ^ 111)
   let qq18 := log (qq16 * ParamV.P u ^ 111)
   let qq19 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq18
   let qq20 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq17 + qq19
   let qq21 := log qq16
   let qq22 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq21
   let qq23 := log qq15
   let qq24 := ParamV.P u ^ 110
   let qq25 := qq20 + (qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq23 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log qq24)))
   let qq26 := log (ParamV.P u)
   have qq27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1110000 qq26
   have qq28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1) _ qq27
   have qq29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) _ qq28
   have qq30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq25 _ qq29
   let qq31 := qq15 + qq24
   let qq32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * qq31
   let qq33 := log qq32
   let qq34 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq33
   let qq35 := log qq31
   let qq36 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq35
   let qq37 := qq34 + qq36
   let qq38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * qq15
   let qq39 := log qq38
   let qq40 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq39
   let qq41 := log qq26
   let qq42 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 qq41
   let qq43 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + qq42
   let qq44 := qq40 + qq43
   let qq45 := qq37 + qq44
   let qq46 : ℝ := Nat.cast (Param.r u.base)
   let qq47 := log qq46
   let qq48 := log qq47
   let qq49 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 qq48
   let qq50 := qq49 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114570000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq51 : ℝ := Nat.cast u.base.t
   let qq52 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq51
   let qq53 := log qq52
   let qq54 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 qq53
   let qq55 := log qq51
   let qq56 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 qq55
   let qq57 := qq56 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq58 := qq54 + qq57
   let qq59 := qq50 + qq58
   let qq60 := qq45 + qq59
   have qq61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq30
   let qq62 := OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq26 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1)))
   let qq63 := OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1110000 qq26
   let qq64 := qq63 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1)))
   have qq65 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 111 (qq62 + qq25 + qq60) (qq64 + qq25 + qq60) qq26 qq61
   have qq66 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq17
   have qq67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq19 _ qq66
   have qq68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq23 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log qq24))) _ qq67
   have qq69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq62 _ qq68
   have qq70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq69
   have qq71 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 111
   have qq72 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq65 qq70 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq71)
   let qq73 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq17 + qq19
   have qq74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log qq24)
   have qq75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq23) _ qq74
   have qq76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq75
   have qq77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq76
   have qq78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq62 _ qq77
   have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq78
   let qq80 := qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq23 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq24))
   let qq81 := qq73 + qq80
   have qq82 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1100000 qq26
   have qq83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1) _ qq82
   have qq84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) _ qq83
   have qq85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq84
   have qq86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq85
   let qq87 := OAI.NumberTheory.HeckeWeil.Money.scale 1100000 qq26
   let qq88 := OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1 + qq87
   let qq89 := qq88 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) + qq81 + qq60
   have qq90 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 110 (qq62 + qq81 + qq60) qq89 qq26 qq86
   have qq91 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 110
   have qq92 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq91
   have qq93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq79 qq90 qq92
   have qq94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq72 qq93
   have qq95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have qq96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq87 _ qq95
   have qq97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) _ qq96
   have qq98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq97
   have qq99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq98
   let qq100 := OAI.NumberTheory.HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1 + qq87
   let qq101 := qq100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) + qq81
   let qq102 := qq101 + qq60
   have qq103 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq102 qq89 1 qq99
   have qq104 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1)) _ qq104
   have qq106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq100 _ qq105
   have qq107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq106
   have qq108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq107
   have qq109 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 1 qq102 (qq100 + (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) + qq81 + qq60)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq108
   have qq110 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq103 qq109 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have qq111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 qq57 _ qq54 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ qq56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   have qq112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq45 _ qq111
   have qq113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq101 _ qq112
   have qq114 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq108 qq113 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have qq115 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114580000 3402823669209384634633746074317682114580000 (log 1)
   have qq116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq115
   have qq117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq116
   have qq118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq100 _ qq117
   have qq119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq118
   let qq120 := qq50 + (qq54 + (qq56 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   let qq121 := qq45 + qq120
   have qq122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq119
   have qq123 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have qq124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3402823669209384634633746074317682114580000 _) qq122 qq123
   have qq125 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq114 qq124
   have qq126 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq110 qq125
   have qq127 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq94 qq126
   have qq128 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229150000 10000 (log 1)
   have qq129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036180000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq128
   have qq130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq129
   have qq131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq100 _ qq130
   have qq132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq131
   have qq133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq132
   have qq134 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036170000 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229160000 (log 1)) _ qq134
   have qq136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq135
   have qq137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq100 _ qq136
   have qq138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq137
   have qq139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq138
   have qq140 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq139
   have qq141 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq133 qq140
   have qq142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq43 _ qq40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have qq143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq120 _ qq142
   let qq144 := qq100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036180000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq81
   have qq145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq144 _ qq143
   have qq146 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq141 qq145 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1))
   let qq147 := qq40 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + qq42)
   have qq148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq147 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ qq34 qq36 qq33 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq33))
   have qq149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq120 _ qq148
   have qq150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq144 _ qq149
   have qq151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036180000 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)) _ qq151
   have qq153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq152
   have qq154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq100 _ qq153
   have qq155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq154
   let qq156 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33
   have qq157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq156 + qq36 + qq147 + qq120) _ qq155
   have qq158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq147 qq35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq36 _ qq156 qq35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq35)))
   let qq159 := qq100 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036190000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)))
   have qq160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq159 + qq81) _ qq158
   have qq161 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq157 qq160
   let qq169 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq31
   let qq170 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 qq32 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let qq171 := qq169 + qq170
   have qq172 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq15
   have qq173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq24) _ qq172
   have qq174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ qq173
   have qq175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq171 _ qq174
   have qq176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq24
   have qq177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq15) _ qq176
   have qq178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ qq177
   have qq179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq171 _ qq178
   have qq180 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq175 qq179
   let qq183 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq15
   let qq184 := qq183 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq24
   let qq185 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + qq184
   let qq186 := qq185 + qq171
   have qq187 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 qq186 (qq185 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq31 + qq170)) qq31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq171 _ _ qq31
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq169 _ qq170 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq31)))
   have qq188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq185 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 qq170 _ qq169 qq32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ qq32
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 qq32)))
   let qq189 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq32
   let qq190 := qq169 + (qq189 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq191 := qq185 + qq190
   have qq192 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 qq186 qq191 qq32 qq188
   let qq194 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq184
   let qq195 := qq194 + qq190
   have qq196 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 qq195 qq191 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ qq185 qq190 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ qq184 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
   have qq197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq197
   have qq199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq169 _ qq198
   have qq200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq194 _ qq199
   let qq201 := qq194 + (qq169 + (qq189 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq202 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 qq195 qq201 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq200
   have qq206 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq206
   have qq208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq169 _ qq207
   have qq209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq194 _ qq208
   let qq210 := qq169 + (qq189 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq211 := qq194 + qq210
   have qq212 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 qq211 qq201 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq209
   have qq213 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 1
   have qq214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq184 _ qq213
   have qq215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq210 _ qq214
   have qq216 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 qq211 (qq185 + qq210) 1 qq215
   have qq218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq218
   have qq220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq169 _ qq219
   have qq221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq185 _ qq220
   have qq224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq15 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq24)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 qq170 _ qq169 qq32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ qq189 _ qq32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 qq32)))
   have qq231 := fun (qq162 : qq31 = qq31) (qq163 : OAI.NumberTheory.HeckeWeil.Money.scale 1 qq32 = OAI.NumberTheory.HeckeWeil.Money.scale 2 qq31)
     (qq164 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq165 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (qq166 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ qq15) (qq167 : 0 < qq24) =>
     have qq181 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq162 :); have qq182 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq180 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq171 _ _ qq31
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq169 _ qq170 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq31))) qq181 :); have qq193 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq187 qq192
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq163) :); have qq203 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq196 qq202 qq164 :); have qq204 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq193 qq203 :);
     have qq205 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq182 qq204 :); have qq217 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq212 qq216 qq165 :);
     have qq222 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq221 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq185 _ qq190 qq15 qq174) qq166 :); have qq223 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq217 qq222 :);
     have qq229 := (fun (qq168 : qq32 ≤ 0) => have qq225 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq224 (@OAI.NumberTheory.HeckeWeil.Money.payZero 5000 _) qq168 :); have qq226 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 9999 _ _ _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq190 qq24 qq178) qq167) qq225 :);
     have qq227 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq223 qq226 :); have qq228 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq205 qq227 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq228 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq229 :)
   have qq232 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq31
   have qq233 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 qq31
   have qq234 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have qq235 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have qq236 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast q.val)
   have qq237 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ qq235 qq236
   have qq238 := Nat.Prime.two_le (@Subtype.property ℕ (fun p => Nat.Prime p) q)
   have qq239 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq237 qq238
   have qq240 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq234 qq239
   have qq241 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq51 qq234
   have qq242 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq46
   have qq243 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have qq244 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq243 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq51 qq51 qq235 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq51)))
   have qq245 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq242 qq244
   have qq246 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq245 (Param.r_eq u.base)
   have qq247 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq246
   have qq248 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq241 qq247
   have qq249 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 qq248
   have qq250 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have qq251 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq46 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq250 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq46 qq46 _ _ qq242 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq46 99))
   have qq252 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have qq253 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq251 qq252
   have qq254 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq253 (@And.left _ _ (@ParamV.P_bounds u))
   have qq255 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq249 qq254
   have qq256 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 110 qq255
   have qq257 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq231 qq232 qq233 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper qq240 qq256
   have qq258 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq257
   have qq259 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq258
   have qq260 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq150 qq161 qq259
   have qq261 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq146 qq260
   let qq262 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq35
   let qq263 := qq156 + qq262
   have qq264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq263 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq43 _ qq40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq42 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have qq265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq120 _ qq264
   let qq266 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq23
   let qq267 := qq266 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq24)
   let qq268 := qq22 + qq267
   let qq269 := qq159 + (qq73 + qq268)
   have qq270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq269 _ qq265
   have qq271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq267 _ qq22 qq23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq266 _ _ qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq23)))
   have qq272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq159 _ qq271
   have qq273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq263 + qq147 + qq120) _ qq272
   have qq274 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq270 qq273
   have qq275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq120 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq44 _ qq263 qq39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq40 _ qq43 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq39)))
   have qq276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq269 _ qq275
   let qq282 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + qq183
   let qq283 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq38 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let qq284 := qq282 + qq283
   let qq285 := OAI.NumberTheory.HeckeWeil.Money.scale 40000 qq38
   let qq286 := qq285 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let qq287 := qq282 + qq286
   have qq288 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 2 qq284 qq287 qq38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ _ _ qq38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000 _ _ _ qq38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 qq38)))
   have qq293 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 qq38
   have qq294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq293
   have qq295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq15) _ qq294
   have qq296 := OAI.NumberTheory.HeckeWeil.Money.payZero 20000 (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq15 + qq283)
   have qq303 := fun (qq277 : OAI.NumberTheory.HeckeWeil.Money.scale 2 qq38 = OAI.NumberTheory.HeckeWeil.Money.scale 1 qq15) (qq278 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq279 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (qq280 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ qq15) => have qq289 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 _ _ qq15
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq183 _ _ qq15 qq172))) qq288 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq277) :);
     have qq290 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ qq287 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ qq282 qq286 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ qq183 _ qq213))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 qq286 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ qq285 _ qq197))) qq278 :); have qq291 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq289 qq290 :); have qq292 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ qq285 _ qq206)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ qq282 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ qq183 _ qq213))) qq279 :); have qq301 := (fun
     (qq281 : qq38 ≤ 0) => have qq297 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq295 qq296 qq281 :); have qq298 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ qq287 _ _ qq15
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq286 _ qq282 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ qq285 _ qq218)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq282 _ qq286 qq15
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq183 _ _ qq15 qq172)) qq280) qq297 :); have qq299 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq292 qq298 :);
     have qq300 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq291 qq299 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq300 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq301 :)
   have qq304 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 0 1 qq15
   have qq305 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq303 qq304 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper qq240
   have qq306 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq305
   have qq307 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq306
   have qq308 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq274 qq276 qq307
   have qq309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq159 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ qq268 qq20 qq21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ qq22 qq267 qq21
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq21)))
   let qq310 := qq263 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq39 + qq43)
   let qq311 := qq310 + qq120
   have qq312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq311 _ qq309
   have qq313 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq312 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ qq269 qq311 qq17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ qq159 qq17
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq20 qq73 qq268 qq17 qq67)))
   have qq314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq18
   have qq315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq17) _ qq314
   have qq316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq21 + qq267) _ qq315
   have qq317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq159 _ qq316
   have qq318 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq311 _ qq317
   have qq319 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv qq15 2
   have qq320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq15
   have qq321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq235
   have qq322 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
   have qq323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq321 qq322
   have qq324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq320 qq323
   have qq325 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq15 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
   have qq326 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq324 qq325
   have qq327 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq319 qq326
   have qq328 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq16
   have qq329 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq327 qq328
   have qq336 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 55
   have qq337 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos qq336 qq255
   have qq342 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 3402823669209384634633746074317682114560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq49 _ qq342
   have qq344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq54 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ qq343
   have qq345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ qq344
   let qq346 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq18 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq21 + qq267)
   let qq347 := qq159 + qq346
   have qq348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq347 _ qq345
   have qq349 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 qq55
   have qq350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq349
   have qq351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq54 _ qq350
   have qq352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq50 _ qq351
   have qq353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ qq352
   have qq354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq347 _ qq353
   have qq355 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq348 qq354
   let qq356 := qq49 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq357 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 qq53
   have qq358 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq357
   have qq359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq356 _ qq358
   have qq360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ qq359
   have qq361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq347 _ qq360
   have qq369 := fun (qq362 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq363 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq367 := (fun (qq364 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
     have qq365 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 6930 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ qq206)) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ qq213)) qq363)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ qq218) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq364) :);
     have qq366 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 6931 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ qq213)) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ qq197)) qq362) qq365 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ qq366 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq367 :)
   have qq370 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq369 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have qq371 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have qq372 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have qq373 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq374 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have qq375 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq374 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have qq376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq372 qq375
   have qq377 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq376 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have qq378 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq371 qq377
   have qq379 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq378
   have qq380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq51
   have qq381 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq379 qq380
   have qq382 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq381 (Param.t_big u.base)
   have qq383 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq382
   have qq384 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq370 qq383
   have qq385 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq384
   have qq386 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq385
   have qq387 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq355 qq361 qq386
   have qq392 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997996296348381104921854842335049427688363050035092 1
   have qq393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq87 _ qq392
   have qq394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036190000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) _ qq393
   have qq395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq346 _ qq394
   let qq396 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 qq53
   let qq397 := qq310 + (qq356 + (qq396 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have qq398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq397 _ qq395
   let qq399 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + qq87
   let qq400 := qq399 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036190000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq346 + qq397
   have qq401 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999710906990099712151472347761513407544129714332 6931 qq400 (qq347 + qq397) 1 qq398
   have qq402 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036190000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109069900997121514723477615134075441297143320000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)) _ qq402
   have qq404 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq403
   have qq405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq399 _ qq404
   have qq406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq346 _ qq405
   have qq407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq397 _ qq406
   let qq408 := qq399 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999994218582169071240249449457617257812181269179510000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq346 + qq397
   have qq409 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999710906990099712151472347761513407544129714332 10000 qq400 qq408 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq407
   have qq410 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq401 qq409 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have qq411 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109090317939136771031285417610521347389830700000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109491851132103478418172199647290833879348810000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)) _ qq411
   have qq413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq412
   have qq414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq399 _ qq413
   have qq415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq346 _ qq414
   have qq416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq397 _ qq415
   let qq417 := qq399 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109090317939136771031285417610521347389830700000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq346 + qq397
   have qq418 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999710949185113210347841817219964729083387934881 10000 qq417 qq408 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq416
   have qq419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1
   have qq420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq87 _ qq419
   have qq421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109090317939136771031285417610521347389830700000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) _ qq420
   have qq422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq346 _ qq421
   have qq423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq397 _ qq422
   let qq424 := OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996303154028443340624111602541576323727279155092 1 + qq87
   let qq425 := qq424 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109090317939136771031285417610521347389830700000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)))
   let qq426 := qq425 + qq346
   have qq427 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999710949185113210347841817219964729083387934881 6932 qq417 (qq426 + qq397) 1 qq423
   have qq428 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq418 qq427 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have qq429 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq410 qq428
   have qq430 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55) _ qq430
   have qq432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq396 _ qq431
   have qq433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq356 _ qq432
   have qq434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ qq433
   have qq435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq426 _ qq434
   have qq436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ qq356 qq55
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ qq57 qq396 qq55 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ qq56 _ qq55 qq349)))
   have qq437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq426 _ qq436
   have qq438 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq435 qq437 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ qq51 (@exp_pos _) qq382)
   let qq439 := qq356 + (qq396 + qq57)
   have qq440 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq439 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq44 _ qq263 qq39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq40 _ qq43 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq39)))
   have qq441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq426 _ qq440
   have qq442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq21
   have qq443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq267 _ qq442
   have qq444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq18) _ qq443
   have qq445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq425 _ qq444
   let qq446 := qq263 + qq44 + qq439
   have qq447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq446 _ qq445
   have qq450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq439 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq263 _ qq44 qq33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq156 qq34 qq262 qq33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq33)))
   let qq451 := qq20 + qq268
   let qq452 := qq425 + qq451
   have qq453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq452 _ qq450
   have qq454 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 110
   have qq455 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 109
   have qq456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq252 qq455
   have qq457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 109
   have qq458 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq456 qq457
   have qq459 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq454 qq458
   have qq460 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq320 qq459
   have qq461 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq235 qq460
   have qq462 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 111
   have qq463 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 110
   have qq464 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq252 qq463
   have qq465 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 110
   have qq466 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq464 qq465
   have qq467 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq462 qq466
   have qq468 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq467 qq328
   have qq469 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (ParamV.P u ^ 111 :) qq16
   have qq470 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq468 qq469
   have qq471 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq461 qq470
   let qq479 := qq34 + qq262
   let qq480 := qq479 + qq44
   have qq481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq480 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 qq58 _ qq356 qq53
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 qq54 qq396 qq57 qq53 qq357))
   have qq482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq452 _ qq481
   have qq483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq480 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 qq356 _ qq58 qq48
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 qq49 _ _ qq48
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 qq48)))
   have qq484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq452 _ qq483
   have qq485 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq52
   have qq486 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq47
   let qq488 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq51)
   have qq492 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq52
   have qq493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq488) _ qq492
   have qq494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq47) _ qq493
   have qq495 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq488
   let qq496 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq52
   have qq497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq496 _ qq495
   have qq498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq47) _ qq497
   have qq504 := fun (qq487 : qq488 = qq52) (qq489 : qq488 ≤ qq47) => have qq491 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq487 :); have qq499 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq494 qq498 qq491 :);
     have qq502 := (fun (qq490 : qq47 < qq52) => have qq500 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq488 qq47 qq498 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq47)) qq489) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq47 qq52 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq47)) qq494 qq490) :); have qq501 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq499 qq500 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq501 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq502 :)
   have qq505 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq51 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq506 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq505 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq234)
   have qq507 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq241 qq247
   have qq508 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq504 qq506 qq507
   have qq509 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq485 _ _ _ qq486 qq384 qq508
   have qq510 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq482 qq484 qq509
   have qq511 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109069900997121514723477615134075441297143340000 20416942015256307807802476445906092687360000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)) _ qq511
   have qq513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq512
   have qq514 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq424 _ qq513
   have qq515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq451 _ qq514
   let qq516 := qq356 + qq58
   let qq517 := qq480 + qq516
   have qq518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq517 _ qq515
   let qq519 := qq424 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109069900997121514723477615134075441297143340000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)))
   let qq520 := qq519 + qq451
   have qq521 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 6 (qq520 + qq517) (qq452 + qq517) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq518
   have qq522 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq521 qq484
   have qq523 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq479 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 qq43 _ qq40 qq41
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 qq42 _ _ qq41
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 qq41)))
   have qq524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq516 _ qq523
   have qq525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq520 _ qq524
   have qq526 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq26
   let qq528 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq47
   have qq530 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq47
   have qq535 := fun (qq527 : 0 < qq528) => have qq533 := (fun (qq529 : qq47 ≤ 0) => have qq531 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq530 qq529 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq531 qq527 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq533 :)
   let qq537 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq528
   let qq538 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq47
   let qq543 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq47
   let qq544 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq52 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq488
   let qq545 := qq543 + qq537 + qq544
   have qq546 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq545 (qq538 + qq537 + qq544) qq47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ qq538 qq537 qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq47)))
   have qq547 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq545 (qq543 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq528 + qq544) qq528 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq544 qq528
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq537 _ qq543 qq528 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq528)))
   have qq551 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq52
   have qq552 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 qq488) _ qq551
   have qq553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq543 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq528) _ qq552
   have qq554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq543 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq528) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ qq496 qq488
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq488))
   have qq564 := fun (qq536 : qq537 = qq538) (qq539 : qq488 = qq52) (qq540 : qq488 ≤ qq47) (qq541 : 0 < qq52) => have qq548 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq536 :);
     have qq549 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq546 qq547 qq548 :); have qq550 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq539 :);
     have qq555 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq553 qq554 qq550 :); have qq556 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq549 qq555 :);
     have qq557 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq554 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq543 qq538 _ qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq47))) qq540 :); have qq562 := (fun (qq542 : qq528 ≤ 0) => have qq558 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq544 qq528
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq537 _ qq538 qq528 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq528))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) qq542 :);
     have qq559 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq52 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq544 _ qq52 qq552) qq541) qq558 :); have qq560 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq557 qq559 :);
     have qq561 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq556 qq560 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq561 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq562 :)
   have qq565 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq47
   have qq566 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq564 qq565 qq506 qq507 qq384
   have qq567 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq535 qq566
   let qq569 := log (qq46 ^ 100)
   let qq575 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq26
   let qq576 := qq575 + qq543
   let qq577 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq569
   let qq578 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq52 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq488)
   let qq579 := qq575 + qq538
   let qq580 := qq579 + qq578
   have qq581 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq576 + qq578) qq580 qq47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq543 qq538 _ qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq47)))
   have qq582 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq569
   have qq583 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq488) _ qq582
   have qq584 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq52) _ qq583
   have qq585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq576 _ qq584
   have qq588 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 qq488
   have qq589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq569) _ qq588
   have qq590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq496 _ qq589
   have qq591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq576 _ qq590
   let qq597 := qq575 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq47
   have qq598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq597 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq496 qq569 qq583)
   have qq599 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq26
   have qq600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq47) _ qq599
   have qq601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq496 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq488)) _ qq600
   have qq603 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq47 + (qq496 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq488)))
   have qq604 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq52
   have qq605 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq488) _ qq604
   have qq606 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq47) _ qq605
   have qq608 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 qq47
   have qq609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq575 _ qq608
   have qq610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq578 _ qq609
   have qq611 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (qq597 + qq578) qq580 qq47 qq610
   have qq618 := fun (qq568 : qq569 = qq538) (qq570 : qq488 = qq52) (qq571 : qq488 ≤ qq47) (qq572 : qq569 ≤ qq26) (qq573 : 0 < qq52) => have qq586 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq568 :);
     have qq587 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq581 qq585 qq586 :); have qq592 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq570 :); have qq593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ qq576 qq52 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq496 _ _ qq52 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq52))) qq591 qq592 :);
     have qq594 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq591 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq576 _ _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq543 _ qq575 qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq47))) qq571 :); have qq595 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq593 qq594 :); have qq596 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq587 qq595 :);
     have qq602 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq598 qq601 qq572 :); have qq607 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq603 qq606 qq573 :); have qq616 := (fun
     (qq574 : qq26 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 qq47) => have qq612 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq597 _ qq578 qq26 qq600) qq611 qq574 :);
     have qq613 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq607 qq612 :); have qq614 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq602 qq613 :); have qq615 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq596 qq614 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ qq615 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq616 :)
   have qq619 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq46 100
   have qq620 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq249 qq254
   have qq621 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq618 qq619 qq506 qq507 qq620 qq384
   have qq622 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 qq47) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq47 qq48 qq486 6) _ _ _ qq526 qq567 qq621
   have qq623 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq522 qq525 qq622
   let qq624 := qq479 + (qq40 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 qq41))
   have qq625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq624 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ qq356 qq58 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ qq49 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _)))
   have qq626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq520 _ qq625
   have qq627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq267 _ qq22 qq23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq266 _ _ qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq23)))
   have qq628 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq519 _ qq627
   let qq629 := qq49 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq58
   let qq630 := qq624 + qq629
   have qq631 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq630 _ qq628
   have qq632 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq633 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq15
   have qq634 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq632 _ _ _ qq633 qq370 qq240
   have qq635 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq626 qq631 qq634
   have qq636 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq623 qq635
   have qq637 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq510 qq636
   let qq638 := qq20 + qq80
   have qq639 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 3402823669209384634633746074317682114560000 1
   have qq640 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq87 _ qq639
   have qq641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) _ qq640
   have qq642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq641
   have qq643 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq630 _ qq642
   have qq644 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ qq630 _ qq41
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 qq480 qq624 qq629 qq41 qq523)) qq643
   have qq645 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109069900997121514723477615134075441297143340000 435561429658801233233119497512663310663680000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1)) _ qq645
   have qq647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq646
   have qq648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq424 _ qq647
   have qq649 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq648
   have qq650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq630 _ qq649
   let qq651 := qq519 + qq638 + qq630
   have qq652 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 128 qq651 (qq424 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq638 + qq630) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq650
   have qq653 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq652
   have qq654 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq644 qq653
   let qq655 := qq480 + qq629
   let qq656 := qq41 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq657 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 340282366920938463463374607431768211456 (qq88 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) + qq638 + qq655) qq651 qq656 qq654
   have qq658 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1100000 10000 qq26
   have qq659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997996299751204774131239476968795502006045164595092 1) _ qq658
   have qq660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229150000 (log 1))) _ qq659
   have qq661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq660
   have qq662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq655 _ qq661
   let qq669 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq52 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq488)
   let qq670 := qq579 + qq669
   have qq671 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq576 + qq669) qq670 qq47 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq576 qq579 _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq543 qq538 qq575 qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq47)))
   have qq674 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 qq488
   have qq675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq569) _ qq674
   have qq676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq496 _ qq675
   have qq677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq576 _ qq676
   let qq683 := qq575 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq47
   have qq684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq488) _ qq582
   have qq685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq496 _ qq684
   have qq686 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq683 _ qq685
   have qq687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq47) _ qq599
   have qq688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq496 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq488)) _ qq687
   have qq690 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq47 + (qq496 + (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq488)))
   have qq691 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq52
   have qq692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq577 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq488) _ qq691
   have qq693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq47) _ qq692
   have qq695 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 qq47
   have qq696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq575 _ qq695
   have qq697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq669 _ qq696
   have qq698 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (qq683 + qq669) qq670 qq47 qq697
   have qq705 := fun (qq663 : qq569 = qq538) (qq664 : qq488 = qq52) (qq665 : qq488 ≤ qq47) (qq666 : qq569 ≤ qq26) (qq667 : 0 < qq52) => have qq672 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq663 :);
     have qq673 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq671 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq669 _ qq576 qq569 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq569
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq577 _ _ qq569 qq582))) qq672 :); have qq678 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq664 :); have qq679 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ qq576 qq52 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq496 _ _ qq52 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq52))) qq677 qq678 :);
     have qq680 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq677 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq576 _ _ qq47 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 qq543 _ qq575 qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq47))) qq665 :); have qq681 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq679 qq680 :); have qq682 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq673 qq681 :);
     have qq689 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq686 qq688 qq666 :); have qq694 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq690 qq693 qq667 :); have qq703 := (fun
     (qq668 : qq26 < OAI.NumberTheory.HeckeWeil.Money.scale 32 qq47) => have qq699 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq683 _ qq669 qq26 qq687) qq698 qq668 :);
     have qq700 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq694 qq699 :); have qq701 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq689 qq700 :); have qq702 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq682 qq701 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ qq702 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq703 :)
   have qq706 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq705 qq619 qq506 qq507 qq620 qq384
   have qq707 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 qq47) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq47 qq48 qq486 5) _ _ _ qq526 qq567 qq706
   have qq708 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq526 128 qq707
   have qq709 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq657 qq662 qq708
   have qq710 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114580000 3402823669209384634633746074317682114570000 (log 1)
   have qq711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq710
   have qq712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq711
   have qq713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq63 _ qq712
   have qq714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq713
   have qq715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq655 _ qq714
   have qq716 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000 6805647338418769269267492148635364229140000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq717 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1)) _ qq716
   have qq718 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq717
   have qq719 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq63 _ qq718
   have qq720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq719
   have qq721 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq655 _ qq720
   let qq722 := qq63 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036160000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) + qq638
   have qq723 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114570000 2 (qq63 + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109505462426780315956710734631588104607807020000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1))) + qq638 + qq655) (qq722 + qq655) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq721
   have qq724 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq480 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114570000 _ qq50 qq58 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114570000 _ _ qq49 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114570000 _)))
   have qq725 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq722 _ qq724
   have qq726 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq723 qq725
   have qq727 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq632 2
   have qq732 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 1
   have qq733 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 88630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq732
   have qq740 := fun (qq728 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq729 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq731 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq728 :); have qq735 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2500 30715692 _))) qq729 :); have qq738 := (fun
     (qq730 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq734 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 88630000 10000 _))) qq733 qq730 :);
     have qq736 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq734 qq735 :); have qq737 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq731 qq736 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq737 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq738 :)
   have qq741 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq740 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have qq742 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq727 OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq741
   have qq743 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq715 qq726 qq742
   have qq744 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq35
   have qq745 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq34 _ qq744
   have qq746 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq44 _ qq745
   have qq747 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq59 _ qq746
   have qq748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq722 _ qq747
   have qq749 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999997109512268074118734725980002123736739972036160000 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114580000 (log 1)) _ qq749
   have qq751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq750
   have qq752 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq63 _ qq751
   have qq753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq638 _ qq752
   have qq754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq60 _ qq753
   have qq755 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 (qq722 + qq60) (qq64 + qq638 + qq60) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq754
   have qq756 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq755 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq60 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq638 qq25 qq64 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 qq80 _ qq20 _ qq76)))
   have qq757 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq31
   have qq758 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq24
   have qq759 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq758 1
   have qq762 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 qq31
   have qq767 := fun (qq760 : 0 < qq32) => have qq765 := (fun (qq761 : qq31 ≤ 0) => have qq763 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq762 qq761 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq763 qq760 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq765 :)
   have qq768 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq767 qq257
   let qq771 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq15
   let qq773 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq24
   have qq774 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 qq15
   have qq775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq773 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31) _ qq774
   have qq776 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 qq24
   have qq777 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31) _ qq776
   have qq778 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq15) _ qq777
   have qq779 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq775 qq778
   have qq782 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (qq771 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq24 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31))
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq15 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq24 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31)) qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 qq771 _ _ qq15 qq774)
   have qq783 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq31
   have qq784 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 qq24) _ qq783
   have qq785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq771 _ qq784
   have qq792 := fun (qq769 : qq31 = qq31) (qq770 : qq771 ≤ qq31) => have qq780 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq769 :); have qq781 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ qq771 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ qq773 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 qq31))) qq779 qq780 :);
     have qq786 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq782 qq785 qq770 :); have qq790 := (fun (qq772 : qq773 < qq31) => have qq787 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ qq771 qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 qq773 _ _ qq24 qq776)))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq771 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq773 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq31))) qq772 :);
     have qq788 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq786 qq787 :); have qq789 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq781 qq788 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq789 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq790 :)
   let qq794 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq23
   have qq800 := fun (qq793 : qq794 ≤ qq35) (qq795 : 0 < qq31) => have qq798 := (fun (qq796 : qq31 < qq771) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ qq31 qq35 qq757 _ qq771 qq794
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq15 qq23 qq633 1) qq795 qq796) qq793 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq798 :)
   let qq824 := OAI.NumberTheory.HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq52
   let qq825 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq17
   let qq826 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq18
   let qq827 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq21
   let qq828 := qq826 + (qq827 + OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq23)
   let qq829 := qq824 + (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 (log 1) + qq825) + qq828
   let qq830 := OAI.NumberTheory.HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq47
   let qq831 := qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq832 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200178176 qq26
   have qq833 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq832
   have qq834 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq831 _ qq833
   have qq835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq829 _ qq834
   let qq836 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq33
   let qq837 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq39
   let qq838 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq35 + qq837
   let qq839 := qq836 + qq838
   let qq840 := OAI.NumberTheory.HeckeWeil.Money.scale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq569
   let qq841 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq41
   let qq842 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + (qq840 + qq841)
   let qq843 := qq839 + qq842
   let qq844 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq48
   let qq845 := OAI.NumberTheory.HeckeWeil.Money.scale 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq488
   let qq846 := qq844 + (qq845 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let qq847 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq53
   let qq848 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq55
   let qq849 := qq848 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let qq850 := qq847 + qq849
   let qq851 := qq846 + qq850
   let qq852 := qq843 + qq851
   have qq853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq852 _ qq835
   let qq854 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq26
   let qq855 := qq854 + qq831
   let qq856 := OAI.NumberTheory.HeckeWeil.Money.scale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200178176 qq26
   let qq857 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq856 + qq831 + qq829 + qq852
   have qq858 := OAI.NumberTheory.HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 111
     (qq855 + qq829 + qq852) qq857 qq26 qq853
   have qq859 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq17
   have qq860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 (log 1)) _ qq859
   have qq861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq824 _ qq860
   have qq862 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq828 _ qq861
   have qq863 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq855 _ qq862
   have qq864 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq852 _ qq863
   let qq867 := OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 qq17
   let qq868 := qq824 + (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 (log 1) + qq867) + qq828
   have qq869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq868 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 _ qq831 qq854 qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq543 qq830 _ qq47
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq47)))
   have qq870 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq852 _ qq869
   let qq871 := qq543 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let qq872 := qq854 + qq871 + qq868
   have qq873 := OAI.NumberTheory.HeckeWeil.Money.payScale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 100 (qq872 + qq852)
     (qq855 + qq868 + qq852) qq47 qq870
   have qq874 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq840 _ qq841 qq569
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq569))
   have qq875 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq839 _ qq874
   have qq876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq851 _ qq875
   have qq877 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq872 _ qq876
   have qq881 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq868 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq854 qq871 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let qq882 := OAI.NumberTheory.HeckeWeil.Money.scale 629522378803736157407243023748771191193599999999999999999999999999999999999999999999999999999999994651779316844674802238433587998039566400352886 qq569 + qq841
   let qq883 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + qq882
   let qq884 := qq839 + qq883
   let qq885 := qq884 + qq851
   have qq886 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq885 _ qq881
   let qq887 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq26
   let qq888 := qq887 + qq871
   let qq889 := qq888 + qq868
   let qq890 := qq889 + qq885
   have qq891 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq890 (qq872 + qq885) 1 qq886
   have qq892 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have qq893 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq892
   have qq894 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq543 _ qq893
   have qq895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq887 _ qq894
   have qq896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq868 _ qq895
   have qq897 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq885 _ qq896
   have qq898 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq890 (qq887 + (qq543 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq868 + qq885) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq897
   have qq900 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq846 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq849 _ qq847 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq848 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have qq901 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq884 _ qq900
   have qq902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq889 _ qq901
   have qq904 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664
     (log 1)
   have qq905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq867 _ qq904
   have qq906 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq824 _ qq905
   have qq907 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq828 _ qq906
   have qq908 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq888 _ qq907
   let qq909 := qq847 + (qq848 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let qq910 := qq846 + qq909
   let qq911 := qq884 + qq910
   have qq912 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq911 _ qq908
   have qq918 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333310421667858723985337059703182142470631718912 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log 1)
   have qq919 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq867 _ qq918
   have qq920 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq824 _ qq919
   have qq921 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq828 _ qq920
   let qq922 := qq887 + (qq543 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333313631211143522276924446252479438908402171904
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq923 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq922 _ qq921
   have qq924 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq911 _ qq923
   have qq925 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq926 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq925
   have qq927 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq543 _ qq926
   have qq928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq887 _ qq927
   have qq929 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (qq824 + (OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666619663917033699997959755349974926432642531328 (log 1) + qq867) + qq828) _ qq928
   have qq930 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq911 _ qq929
   have qq931 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq930
   have qq932 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq924 qq931
   have qq933 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq910 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq883 _ qq839 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq882 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _)))
   let qq934 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333310421667858723985337059703182142470631718912 (log 1) + qq867
   have qq935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq922 + (qq824 + qq934 + qq828)) _ qq933
   have qq937 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq922 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 _ _ qq828 qq52
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq496 qq824 qq934 qq52
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq52)))
   let qq938 := OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + qq882
   let qq939 := qq839 + qq938
   have qq940 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq939 + qq910) _ qq937
   have qq941 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq488
   have qq942 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq941
   have qq943 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq844 _ qq942
   have qq944 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq909 _ qq943
   have qq945 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq939 _ qq944
   let qq946 := qq496 + qq934
   let qq947 := qq946 + qq828
   let qq948 := qq922 + qq947
   have qq949 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq948 _ qq945
   let qq952 := OAI.NumberTheory.HeckeWeil.Money.scale 62952237880373615740724302374877119119359999999999999999999999999999999999999999999999999999999999465177931684467480223843358799803956640035288600 qq488
   let qq953 := qq844 + (qq952 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let qq954 := qq953 + qq909
   have qq955 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq954 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ qq839 qq938 qq33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq156 qq836 qq838 qq33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq33)))
   have qq956 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq948 _ qq955
   have qq957 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333313631211143522276924446252479438908402171904 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq958 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq957
   have qq959 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq543 _ qq958
   have qq960 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq887 _ qq959
   have qq961 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq947 _ qq960
   have qq962 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq156 + qq838 + qq938 + qq954) _ qq961
   have qq963 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq938 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq838 _ qq156 qq35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq837 qq35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq35)))
   have qq964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq954 _ qq963
   let qq965 := qq887 + (qq543 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666622873460318498289547141899272222870412984320
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq966 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq965 + qq947) _ qq964
   have qq967 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq962 qq966
   let qq971 := OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 qq35
   let qq972 := qq971 + qq837
   let qq973 := qq156 + qq972
   have qq974 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
   have qq975 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq882 _ qq974
   have qq976 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq973 _ qq975
   have qq977 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq954 _ qq976
   let qq978 := qq826 + (qq827 + qq266)
   let qq979 := qq965 + (qq946 + qq978)
   have qq980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq979 _ qq977
   have qq981 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq946 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq826 qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq266 _ qq827 qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq23)))
   have qq982 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq965 _ qq981
   have qq983 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq973 + qq938 + qq954) _ qq982
   have qq984 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq980 qq983
   have qq985 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq883 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq972 _ qq156 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq837 _ qq971 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq39)))
   have qq986 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq954 _ qq985
   have qq987 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq979 _ qq986
   let qq989 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333310421667858723985337059703182142470631718912 (log 1) + qq825
   let qq990 := qq496 + qq989
   have qq991 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq990 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq826 qq21
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ qq827 qq266 qq21
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq21)))
   have qq992 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq965 _ qq991
   let qq993 := qq156 + (qq971 + OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 qq39)
   let qq994 := qq993 + qq883
   let qq995 := qq994 + qq954
   have qq996 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq995 _ qq992
   have qq997 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333310421667858723985337059703182142470631718912 (log 1)) _ qq859
   have qq998 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq496 _ qq997
   have qq999 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq978 _ qq998
   have qq1000 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq965 _ qq999
   have qq1001 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq995 _ qq1000
   have qq1002 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq996 qq1001
   have qq1003 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq18
   have qq1004 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq21 + qq266) _ qq1003
   have qq1005 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq990 _ qq1004
   have qq1006 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq965 _ qq1005
   have qq1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq995 _ qq1006
   have qq1009 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1010 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq952 _ qq1009
   have qq1011 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq844 _ qq1010
   have qq1012 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq847 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ qq1011
   have qq1013 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1012
   let qq1014 := qq990 + (OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 qq18 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq21 + qq266))
   let qq1015 := qq965 + qq1014
   have qq1016 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1013
   have qq1017 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq55
   have qq1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq1017
   have qq1019 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq847 _ qq1018
   have qq1020 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq953 _ qq1019
   have qq1021 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1020
   have qq1022 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1021
   have qq1023 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1016 qq1022
   let qq1024 := qq844 + (qq952 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq1025 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq53
   have qq1026 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq1025
   have qq1027 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1024 _ qq1026
   have qq1028 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1027
   have qq1029 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1028
   have qq1035 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have qq1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq55) _ qq1035
   have qq1037 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq53) _ qq1036
   have qq1038 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1024 _ qq1037
   have qq1039 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1038
   have qq1040 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1039
   have qq1041 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq1017
   have qq1042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq53) _ qq1041
   have qq1043 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1024 _ qq1042
   have qq1044 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1043
   have qq1045 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1044
   let qq1047 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq53 + qq849
   have qq1048 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq941
   have qq1049 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq844 _ qq1048
   have qq1050 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1047 _ qq1049
   have qq1051 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq994 _ qq1050
   have qq1052 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1015 _ qq1051
   have qq1053 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq47
   have qq1054 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666622873460318498289547141899272222870412984320
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1053
   have qq1055 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq887 _ qq1054
   have qq1056 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1014 _ qq1055
   let qq1057 := qq844 + (qq845 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let qq1058 := qq1057 + qq1047
   have qq1059 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq994 + qq1058) _ qq1056
   let qq1061 := qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666622873460318498289547141899272222870412984320
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1062 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq26
   have qq1063 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ qq1062
   have qq1064 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1061 _ qq1063
   have qq1065 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1014 _ qq1064
   have qq1066 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq993 + qq842 + qq1058) _ qq1065
   have qq1070 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq842 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq972 _ qq156 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq837 _ qq971 qq39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq39)))
   have qq1071 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1058 _ qq1070
   let qq1072 := OAI.NumberTheory.HeckeWeil.Money.scale 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq26
   let qq1073 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq1072
   let qq1074 := qq1073 + qq1061
   have qq1075 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq1074 + qq1014) _ qq1071
   have qq1076 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq21
   have qq1077 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq266 _ qq1076
   have qq1078 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666618484498349952025245391293585567924021624832 qq18) _ qq1077
   have qq1079 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq990 _ qq1078
   have qq1080 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1074 _ qq1079
   let qq1081 := qq973 + qq842 + qq1058
   have qq1082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1081 _ qq1080
   have qq1084 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1081 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq1074 qq18
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq978 _ qq990 qq18
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq826 _ _ qq18 qq1003)))
   have qq1085 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1058 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq973 _ qq842 qq33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq156 qq836 qq972 qq33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq33)))
   have qq1086 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq1074 + (qq990 + qq978)) _ qq1085
   have qq1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1074 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq990 _ qq978 qq52
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq496 qq824 qq989 qq52
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 qq52)))
   have qq1089 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq836 + qq972 + qq842 + qq1058) _ qq1088
   have qq1094 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq836 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ qq971 qq837 qq35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq35))
   have qq1095 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq842 _ qq1094
   have qq1096 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1058 _ qq1095
   let qq1097 := qq824 + qq989
   let qq1098 := qq1097 + qq978
   let qq1099 := qq1074 + qq1098
   have qq1100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1099 _ qq1096
   have qq1101 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666622873460318498289547141899272222870412984320 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1101
   have qq1103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq830 _ qq1102
   have qq1104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1073 _ qq1103
   have qq1105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1098 _ qq1104
   let qq1106 := qq843 + qq1058
   have qq1107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1106 _ qq1105
   let qq1108 := qq1073 + (qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have qq1109 := OAI.NumberTheory.HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 1 (qq1099 + qq1106)
     (qq1108 + qq1098 + qq1106) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq1107
   have qq1110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1097 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 _ _ qq826 qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq266 _ qq827 qq23
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 qq23)))
   have qq1111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1108 _ qq1110
   have qq1112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1106 _ qq1111
   have qq1113 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1109 qq1112
   let qq1115 := qq1097 + qq828
   let qq1116 := qq1108 + qq1115
   have qq1117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1116 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq1058 qq843 qq53
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq850 qq1047 qq1057 qq53 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq847 _ qq849 qq53 qq1025)))
   have qq1118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq843 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq1057 _ qq850 qq48
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq844 _ _ qq48
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq48)))
   have qq1119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1116 _ qq1118
   have qq1121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248 3538256051243918143092169168075525862719488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1121
   have qq1123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq830 _ qq1122
   have qq1124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1073 _ qq1123
   have qq1125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1124
   let qq1126 := qq1057 + qq850
   let qq1127 := qq843 + qq1126
   have qq1128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1127 _ qq1125
   let qq1129 := qq1073 + (qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq1115
   have qq1130 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (qq1129 + qq1127) (qq1116 + qq1127) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq1128
   have qq1131 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1130 qq1119
   have qq1132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq841 _ qq840 qq41
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq41))
   have qq1133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq839 _ qq1132
   have qq1134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1126 _ qq1133
   have qq1135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1129 _ qq1134
   let qq1139 := qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000004060249202100637746044985815875858299092992
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have qq1140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
   have qq1141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1072 _ qq1140
   have qq1142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1139 _ qq1141
   have qq1143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1142
   let qq1144 := qq839 + (OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) + (qq840 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq41)) + qq1126
   have qq1145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1144 _ qq1143
   have qq1146 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq1127 _ _ qq41 qq1134) qq1145
   have qq1147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248 75482795759870253719299608918944551738015744
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1147
   have qq1149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq830 _ qq1148
   have qq1150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1073 _ qq1149
   have qq1151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1150
   have qq1152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1144 _ qq1151
   let qq1153 := qq1129 + qq1144
   have qq1154 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq1153 (qq1073 + qq1139 + qq1115 + qq1144) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq1152
   have qq1155 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq1154
   have qq1156 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1146 qq1155
   have qq1157 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq1072 + qq1139 + qq1115 + qq1127) qq1153 qq656 qq1156
   have qq1158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 1733 qq26
   have qq1159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq1158
   have qq1160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1139 _ qq1159
   have qq1161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1160
   have qq1162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1127 _ qq1161
   have qq1164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq828 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq989 qq824 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq825 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 589709341873986357182028194679254310453248 _)))
   let qq1165 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq856
   let qq1166 := qq1165 + qq1139
   have qq1167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1166 _ qq1164
   have qq1168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1127 _ qq1167
   have qq1169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000004060249202100637746044985815875858299092992 1179418683747972714364056389358508620906496
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1169
   have qq1171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq830 _ qq1170
   have qq1172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1165 _ qq1171
   have qq1173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq829 _ qq1172
   have qq1174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq1127 _ qq1173
   let qq1175 := qq1165 + (qq830 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq829
   have qq1176 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq1166 + qq829 + qq1127) (qq1175 + qq1127) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq1174
   have qq1177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq850 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq844 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq845 _ qq1009))
   have qq1178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq843 _ qq1177
   have qq1179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1175 _ qq1178
   have qq1180 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1176 qq1179
   have qq1182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have qq1183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1182
   have qq1184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq830 _ qq1183
   have qq1185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq1165 _ qq1184
   have qq1186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq829 _ qq1185
   have qq1187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq852 _ qq1186
   let qq1188 := qq1165 + qq831 + qq829 + qq852
   have qq1189 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq1188 (qq1175 + qq852) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq1187
   have qq1190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq829 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 qq1165 _ qq831 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ qq856 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
   have qq1191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq852 _ qq1190
   have qq1192 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq1188 qq857 1 qq1191
   have qq1201 := fun (qq801 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (qq802 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq656 ≤ qq26) (qq803 : OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq48 < qq41)
     (qq804 : qq53 ≤ qq48) (qq805 : qq53 = log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq55) (qq806 : 0 < qq52) (qq807 : qq18 < qq33) (qq808 : qq18 = qq21 + qq17) (qq809 : qq39 ≤ qq21) (qq810 : qq39 = log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + qq23) (qq811 : qq33 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + qq35) (qq812 : qq569 ≤ qq26) (qq813 : qq488 ≤ qq47) (qq814 : qq488 = qq52) (qq815 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq55) (qq816 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (qq817 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (qq818 : log 1 = 0) (qq819 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (qq820 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (qq821 : qq569 = qq538) (qq822 : qq17 = OAI.NumberTheory.HeckeWeil.Money.scale 111 qq26) => have qq865 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq822 :);
     have qq866 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq858 qq864 qq865 :); have qq878 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq821 :);
     have qq879 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq873 qq877 qq878 :); have qq880 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq866 qq879 :);
     have qq899 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq891 qq898 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq820) :); have qq903 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq897 qq902
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq819) :); have qq913 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq818 :); have qq914 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309831958516849998979877674987463216321265664 _) qq912 qq913 :);
     have qq915 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq903 qq914 :); have qq916 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq899 qq915 :); have qq917 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq880 qq916 :);
     have qq936 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq932 qq935 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq816) :); have qq950 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq814 :);
     have qq951 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq940 qq949 qq950 :); have qq968 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq956 qq967 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq qq33 _ qq811) :);
     have qq969 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq951 qq968 :); have qq970 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq936 qq969 :); have qq988 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq984 qq987
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq39 _ qq810) :); have qq1008 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1002 qq1007 (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq18 _ qq808) :);
     have qq1030 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1023 qq1029 (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq53 _ qq805) :); have qq1031 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq1008 qq1030 :);
     have qq1032 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq988 qq1031 :); have qq1033 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq970 qq1032 :);
     have qq1034 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq917 qq1033 :); have qq1046 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1040 qq1045 qq815 :);
     have qq1060 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1052 qq1059 qq813 :); have qq1067 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 _ _ _ qq569
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 _ qq994 qq1058 qq569
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 314761189401868078703621511874385595596799999999999999999999999999999999999999999999999999999999997325889658422337401119216793999019783200176443 qq842 qq883 qq993 qq569 qq874))) qq1066 qq812 :);
     have qq1068 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq1060 qq1067 :); have qq1069 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq1046 qq1068 :);
     have qq1083 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1075 qq1082 qq809 :); have qq1087 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq1084 qq1086 qq807 :);
     have qq1090 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 31476118940186807870362151187438559559679999999999999999999999999999999999999999999999999999999999732588965842233740111921679399901978320017644300 _) qq1089 qq806 :);
     have qq1091 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq1087 qq1090 :); have qq1092 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1083 qq1091 :);
     have qq1093 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1069 qq1092 :); have qq1120 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1117 qq1119 qq804 :);
     have qq1136 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq1131 qq1135 qq803 :); have qq1137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1120 qq1136 :);
     have qq1163 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1157 qq1162 qq802 :); have qq1181 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq1168 qq1180 qq801 :);
     have qq1193 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq1189 qq1192 qq817 :); have qq1194 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1181 qq1193 :);
     have qq1195 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1163 qq1194 :); have qq1199 := (fun (qq823 : qq35 < qq794) => have qq1114 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq1100 qq1113 qq823 :);
     have qq1138 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq1114 qq1137 :); have qq1196 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq1138 qq1195 :);
     have qq1197 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq1093 qq1196 :); have qq1198 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq1034 qq1197 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq1198 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq1199 :)
   have qq1202 := OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1
   have qq1203 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have qq1218 := fun (qq5 : AutC) (qq6 : qq5 ∈ inertia e ∧ ¬Fixes qq5 L) => have qq1216 := (fun (qq7 : qq5 ∈ inertia e) (qq8 : ¬Fixes qq5 L) => have qq11 := (fun (qq9 : Unram (↥L) q) => qq8 (@Iff.mp _ _
     (@Pads.unram_iff_inertia L q pads qqi3) qq9 e qq5 qq7) :); have qq12 := (And.right (@Ready.protect _ _ qqi1 _ _ qqi3 r _ qq11) :); have qq332 := (fun (qq330 : @Eq (Ram.Orbit L e) (Ram.mk L ⟨qq5, qq7⟩) (@OfNat.ofNat (Ram.Orbit L e)
     (nat_lit 1) (@One.toOfNat1 (Ram.Orbit L e) Ram.instOneOrbit))) => qq8 (Iff.mp (@Ram.mk_eq_one q L e (⟨qq5, qq7⟩)) qq330) :); have qq333 := (@Exists.intro (Ram.Orbit L e) (fun (a : Ram.Orbit L e) => @Ne (Ram.Orbit L e) a (@OfNat.ofNat
     (Ram.Orbit L e) (nat_lit 1) (@One.toOfNat1 (Ram.Orbit L e) Ram.instOneOrbit))) (Ram.mk L ⟨qq5, qq7⟩) qq332 :); have qq334 := (OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq329 (@Ram.diff_lb _ _ qqi3 _ qq333) :);
     have qq335 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq305 qq334 :); have qq338 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq335 qq337 :); have qq339 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq338 :);
     have qq340 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq339 :); have qq341 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq313 qq318 qq340 :); have qq388 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq341 qq387 :);
     have qq389 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq308 qq388 :); have qq390 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq261 qq389 :); have qq391 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq127 qq390 :);
     have qq448 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq305 qq334 :); have qq449 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq441 qq447 qq448 :); have qq1214 := (fun
     (qq13 : (¬2 * (qq15 + ParamV.P u ^ 110) ≤ ParamV.P u ^ 111 * qq16 :)) => have qq472 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq471 qq13 :); have qq473 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq472 :);
     have qq474 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ qq338 qq473 :); have qq475 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq446 qq18
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ qq425 qq18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 qq20 _ qq268 qq18 qq315))) qq453 qq474 :); have qq476 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq449 qq475 :);
     have qq477 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq438 qq476 :); have qq478 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq429 qq477 :);
     have qq1204 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq1201 qq742 qq708 qq622 qq509 qq385 qq384 qq474 qq339 qq448 qq306 qq258 qq620 qq507 qq506 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ qq51
     (@exp_pos _) qq382) qq1202 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one (@log_exp _) qq1203 qq619 qq71 :); have qq1205 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq800 qq1204 qq768 :);
     have qq1206 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq792 qq232 qq1205 :); have qq1207 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq757 _ qq773 _ qq759 qq768 qq1206 :);
     have qq1208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq748 qq756 qq1207 :); have qq1209 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq743 qq1208 :);
     have qq1210 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq709 qq1209 :); have qq1211 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq637 qq1210 :);
     have qq1212 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq478 qq1211 :); have qq1213 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq391 qq1212 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq1213 :) :); (LE.le.trans qq12
     (Classical.byContradiction qq1214) :) :); (@And.casesOn _ _ ((fun x => diffLog (↥K) q ≤ ParamV.P u ^ 111 * qq16 : (qq5 ∈ inertia e ∧ ¬Fixes qq5 L → Prop)) :) qq6 qq1216 :)
   have qq1220 := fun (qq2 : τ ∈ active F K) (qq4 : ∃ g ∈ inertia e, ¬Fixes g L) => @Exists.casesOn _ _ ((fun x => diffLog (↥K) q ≤ ParamV.P u ^ 111 * qq16 : ((∃ g ∈ inertia e, ¬Fixes g L) → Prop)) :) qq4 qq1218
   exact @And.casesOn _ _ ((fun x => diffLog (↥K) q ≤ ParamV.P u ^ 111 * qq16 : ((τ ∈ active F K ∧ ∃ g ∈ inertia e, ¬Fixes g L) → Prop)) :) qq1 qq1220)

set_option maxHeartbeats 4000000 in
lemma light (t : u.Index → Term A) (le : F ≤ K)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (small : Nat.card ι ≤ u.d + 1)
    (r : ∀ i, Ready u K θ (L i))
    (h : ∀ j, ∃ i, (t j).T.Defined (L i) (t j).hor)
    (s : Finset Nat.Primes) (hs : ∀ q ∈ s, Unram F q) :
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ (t i).z σ ≠ (t i).z τ then (1 : ℝ) else 0)
      ≤ u.P ^ Param.A := by
  letI := Fintype.ofFinite ι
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
    obtain ⟨e, rfl⟩ := padRes_surjective K q w
    change _ ≤ u.P ^ 111 * ∑ i, localDiff (L i) e
    have hP := pow_nonneg u.P_pos.le 111
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j, σ, τ, hi, hne⟩ := hex
        obtain ⟨i, hh⟩ := h j
        exact ((t j).pay le hh (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg (fun _ _ => Ram.diff_nonneg _ _))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ qi2
     have q1 := @Finset.mul_sum Nat.Primes ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring s (fun q => ∑ i, diffLog (↥(L i)) q) (ParamV.P u ^ 111 :)
     have q2 := @congrArg _ Prop _ _ (fun _a => _a ≤ ParamV.P u ^ Param.A :) (Eq.symm q1)
     have q3 := @Finset.sum_comm ι ℝ Nat.Primes CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring.toAddCommMonoid s Finset.univ (fun i i_1 => diffLog (↥(L i_1)) i)
     have q4 := @congrArg _ Prop _ _ (fun _a => ParamV.P u ^ 111 * _a ≤ ParamV.P u ^ Param.A :) q3
     have q5 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have q6 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have q10 := fun (q7 : ι) (q8 : q7 ∈ Finset.univ) => LE.le.trans (@Spec.sum_diffLog_le _ (qi2 q7) s) (@Ready.disc _ _ qi1 _ _ (qi2 q7) (r q7))
     have q11 := @pow_nonneg _ _ _ _ Real.instZeroLEOneClass q5 (LT.lt.le (ParamV.P_pos u)) 111
     have q12 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q5 (@Finset.sum_le_sum _ _ _ _ _ _ _ q6 q10) q11
     have q13 := @Finset.sum_const ι ℝ Finset.univ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring.toAddCommMonoid (ParamV.P u ^ 900 :)
     have q14 := @congrArg _ Prop _ _ (fun _a => ParamV.P u ^ 111 * _a ≤ ParamV.P u ^ Param.A :) q13
     have q15 := @nsmul_eq_mul ℝ semiring.toNonAssocSemiring (Finset.card (α := ι) Finset.univ) (ParamV.P u ^ 900 :)
     have q16 := @congrArg _ Prop _ _ (fun _a => ParamV.P u ^ 111 * _a ≤ ParamV.P u ^ Param.A :) q15
     have q17 := @congrArg _ Prop _ _ (fun _a => ParamV.P u ^ 111 * (Nat.cast _a * ParamV.P u ^ 900) ≤ ParamV.P u ^ Param.A :) (@Finset.card_univ ι this)
     have q18 := @congrArg _ Prop _ _ (fun _a => ParamV.P u ^ 111 * (Nat.cast _a * ParamV.P u ^ 900) ≤ ParamV.P u ^ Param.A :) (Eq.symm (@Nat.card_eq_fintype_card ι this))
     let q20 : ℝ := Nat.cast u.base.t
     let q21 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q20
     let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q21
     let q23 := log (ParamV.P u ^ 2000)
     let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q23
     let q25 := log (ParamV.P u ^ 900)
     let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q25
     let q27 := ParamV.P u ^ 111
     let q28 := log q27
     let q29 : ℝ := Nat.cast (Nat.card ι)
     let q30 := q29 * q27
     let q31 := log q30
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q31
     let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q28 + q32
     let q34 := q26 + q33
     let q35 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q24) + q34
     let q36 : ℝ := Nat.cast (Param.r u.base)
     let q37 := log q36
     let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q37
     let q39 := q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q40 := log (ParamV.P u)
     have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 q40
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q41
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q42
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q43
     let q45 := log q29
     let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q45
     let q47 := ParamV.P u ^ 900 * q30
     let q48 := log q47
     let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q48
     let q50 := q46 + q49
     let q51 := log (q36 ^ 100)
     let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q51
     let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q37)
     let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q40) + q53
     let q55 := q52 + q54
     let q56 := q50 + q55
     let q57 := ParamV.P u ^ 100
     let q58 := log q57
     let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q58
     let q60 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q20)
     let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q60
     let q62 := q61 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q63 := log q21
     let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q63
     let q65 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q20)
     let q66 := q65 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q67 := q64 + q66
     let q68 := q59 + q62 + q67
     let q69 := q56 + q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q44
     let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q40 + q39
     let q72 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496000 q40
     let q73 := q72 + q39 + q35
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 2000 (q71 + q35 + q69)
       (q73 + q69) q40 q70
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q23
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q76
     have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q77
     have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q78
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q79
     have q81 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 2000
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q80 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q81)
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q25
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q83
     let q85 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q23
     let q86 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q85)
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q84
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q88
     let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
     let q91 := q86 + (q90 + q33)
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7656353255721115427925928667214784757759999999999999999999999999999999999999999999999999999999999934954072772435234081278246340516697429193523200 q40
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q92
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q94
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q95
     let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7656353255721115427925928667214784757759999999999999999999999999999999999999999999999999999999999934954072772435234081278246340516697429193523200 q40 + q39
     have q98 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 900 (q71 + q91 + q69)
       (q97 + q91 + q69) q40 q96
     have q99 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 900
     have q100 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q99
     have q101 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q98 q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q82 q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q33 q90 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q32 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q28)))
     have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q103
     have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q104
     let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28 + q32
     let q107 := q90 + q106
     let q108 := q86 + q107
     have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7656353255721115427925928667214784757759999999999999999999999999999999999999999999999999999999999934954072772435234081278246340516697429193523200 944283568205604236110864535623156786790399999999999999999999999999999999999999999999999999999999991977668975267012203357650381997059349600534528 q40
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q109
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _ q111
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q112
     let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8600636823926719664036793202837941544550399999999999999999999999999999999999999999999999999999999926931741747702246284635896722513756778794057728 q40
     let q115 := q114 + q39 + q108 + q69
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 111 (q97 + q108 + q69) q115 q40 q113
     have q117 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 111
     have q118 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q116 q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _ q39 q114 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _ q38 _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q37)))
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q120
     let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
     let q123 := q122 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q124 := q114 + q123 + q108
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payScale 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 100 (q124 + q69) q115 q37 q121
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q55 _ q50 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q52 _ q54 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q51)))
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q36 100
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q125 q127 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q128)
     let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 15125551209635714700947001300342096999219199999999999999999999999999999999999999999999999999999999871498157099322051329458579992709653365673423478 q51 + q54
     let q131 := q50 + q130
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q67 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q59 q62 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q58)))
     have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q132
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 q114 _ q123 q40
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 _ _ _ q40
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8600636823926719664036793202837941544550399999999999999999999999999999999999999999999999999999999926931741747702246284635896722513756778794057728 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 q40)))
     let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q58
     let q136 := q135 + q62
     let q137 := q131 + (q136 + q67)
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q134
     let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 9451342741229065822695229721417362073190399999999999999999999999999999999999999999999999999999999919704416500195050071444590760348945382037782528 q40
     let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q139 + q123 + q108 + q137
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 100 (q124 + q137) q140 q40 q138
     have q142 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
     have q143 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q142
     have q144 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q141 q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q129 q144
     have q146 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q119 q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q148
     have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q149
     have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _ q150
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q151
     let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q139
     let q154 := q153 + q123
     let q155 := q154 + q108
     let q156 := q155 + q137
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q156 q140 1 q152
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q158
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q159
     have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _ q161
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q162
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q156 (q153 + (q122 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q108 + q137) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q163
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q157 q164 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q66 _ q64 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q65 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q166
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q168 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q85 _ q170
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q171
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q172
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q173
     let q175 := q64 + (q65 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q176 := q136 + q175
     have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q131 + q176) _ q174
     have q178 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q177 q178
     have q180 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q169 q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q165 q180
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q50 q130 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q49 q46 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q48)))
     let q183 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q85
     let q184 := q22 + q183
     have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q154 + (q184 + q107)) _ q182
     let q186 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q48
     let q187 := q46 + q186 + q130 + q176
     have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q187 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q154 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q107 _ q184 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q90 q26 q106 q25 q83)))
     have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q106 _ q26 q31
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q32 _ _ q31
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q31)))
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q189
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q187 _ q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q188 q191
     have q193 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 1000
     have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 111
     have q195 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q196 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 110
     have q197 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q195 q196
     have q198 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 110
     have q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q197 q198
     have q200 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q194 q199
     have q201 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q29
     have q202 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 900
     have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 899
     have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q195 q203
     have q205 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 899
     have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q204 q205
     have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q202 q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q201 q207
     have q209 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q29 (ParamV.P u ^ 900 :)
     have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q208 q209
     have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q200 q210
     have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q211 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q47 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q27 _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q29 q27))
     have q213 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
     have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
     have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q195 q214
     have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
     have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q215 q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q213 q217
     have q219 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q212 q218
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q130 q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q46 _ q186 q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q45)))
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q154 + (q184 + (q26 + q106))) _ q226
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q32 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q28))
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q228
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q229
     let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q45
     let q232 := q231 + q186
     let q233 := q232 + q130
     let q234 := q233 + q176
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q230
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q227 q235
     have q244 := fun (q237 : 0 < q47) (q238 : (0 ≤ ParamV.P u ^ 900 :)) => have q242 := (fun (q239 : q30 ≤ 0) => have q240 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q238 q239 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q240 q237 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q242 :)
     have q245 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 450
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _ q184 q34 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _ q22 q183 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q21)))
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q250
     have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q62 _ q135 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q61 _ _ q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q60)))
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q252
     let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
     let q255 := q254 + q183 + q34
     let q256 := q154 + q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q253
     have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q20 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q260 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q258 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q259)
     have q261 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q251 q257 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q260)
     let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q20) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 1512555120963571470094700130034209699921919999999999999999999999999999999999999999999999999999999987149815709932205132945857999270965336567342347800 q60
     have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ q267
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q269
     have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q64 + q266) _ q270
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q271
     have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q272
     have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q135 + (q268 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q266 _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q65 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
     have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q274
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q275
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q273 q276
     let q278 := q135 + (q268 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q64 _ q266 q63
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q63))
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q279
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q280
     have q291 := fun (q282 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q283 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q285 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q282 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q283 :); have q289 := (fun (q284 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q287 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q286 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q284) :);
       have q288 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q285 q287 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q288 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q289 :)
     have q292 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q291 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q293 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q295 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q296 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q294 q297
     have q299 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q298 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q300 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q293 q299
     have q301 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q300
     have q302 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20
     have q303 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q301 q302
     have q304 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q303 (Param.t_big u.base)
     have q305 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q304
     have q306 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q292 q305
     have q307 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q277 q281 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q307)
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q309
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q310
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q311
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q255 _ q312
     let q314 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q63
     let q315 := q233 + (q278 + (q314 + q266))
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _ q313
     let q317 := q122 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q318 := q153 + q317 + q255 + q315
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q318 (q256 + q315) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q316
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q255 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q153 _ q317 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q139 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _ q320
     let q322 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q139
     let q323 := q322 + q317 + q255
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q318 (q323 + q315) 1 q321
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q319 q324 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q266 q314 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q326
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q327
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q66 q314 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q65 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q330
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q328 q331 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q20 (@exp_pos _) q304)
     have q333 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q325 q332
     have q334 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q308 q333
     let q335 := q314 + q66
     have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q60
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q336
     have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q337
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ q338
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q339
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q323 _ q340
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q255 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q317 _ q322 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q122 q38 _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q37)))
     let q343 := q61 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q344 := q135 + q343
     let q345 := q344 + q335
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q233 + q345) _ q342
     have q347 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q20 q259
     have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q36
     have q349 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q349 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q20 q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q302))
     have q351 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q348 q350
     have q352 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q351 (Param.r_eq u.base)
     have q353 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q347 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q352)
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q341 q346 q353
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q52 _ q54 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q51))
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q345 _ q355
     let q357 := q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q322 + q357 + q255) _ q356
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q255 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q322 _ q357 q40
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q139 _ _ q40
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 9451342741229065822695229721417362073190399999999999999999999999999999999999999999999999999999999919704416500195050071444590760348945382037782528 7562775604817857350473500650171048499609599999999999999999999999999999999999999999999999999999999935749078549661025664729289996354826682836711739 q40)))
     let q360 := q232 + q55 + q345
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q359
     have q362 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q347 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q352)
     have q363 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q362
     have q364 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q365 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q36 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q364 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q36 q36 _ _ q348 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q36 99))
     have q366 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q365 q195
     have q367 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q366 (@And.left _ _ (@ParamV.P_bounds u))
     have q368 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q363 q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q358 q361 q368
     let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 q40
     let q371 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q370
     let q372 := q371 + q357
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q34 q23
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q183 q254 q23
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q24 q85 _ q23 q75)))
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q373
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q345 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q232 _ q55 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q186 q49 q231 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q48)))
     let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q24
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q372 + (q254 + q376 + q34)) _ q375
     have q380 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 55
     have q385 := fun (q378 : 0 < q27) => have q383 := (fun (q379 : ParamV.P u ≤ 0) => have q381 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q380 q379 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q381 q378 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q383 :)
     have q393 := fun (q386 : 0 < q30) (q387 : 0 ≤ q29) => have q391 := (fun (q388 : q27 ≤ 0) => have q389 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q387 q388 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q389 q386 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q391 :)
     have q394 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q201
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _ _ q34 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q254 q22 q376 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 q21)))
     let q404 := q231 + q49
     let q405 := q404 + q55
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q405 + q345) _ q403
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 756277560481785735047350065017104849960959999999999999999999999999999999999999999999999999999999993574907854966102566472928999635482668283671173900 _) q406 q306
     have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q63
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q408
     have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q344 _ q409
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q410
     let q412 := q22 + q376 + q34
     let q413 := q372 + q412
     have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q413 _ q411
     have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q54 _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q53 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     let q416 := q344 + q67
     have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q415
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q413 _ q417
     have q419 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q21
     have q420 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q37
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q60) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q21)
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q37) _ q424
     have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q37) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q254 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q60))
     have q432 := fun (q421 : q60 = q21) (q422 : q60 ≤ q37) => have q427 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q425 q426 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q421) :); have q430 := (fun (q423 : q37 < q21) =>
       have q428 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q60 q37 q426 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q37)) q422) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q37 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q37)) q425 q423) :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q427 q428 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q429 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q430 :)
     have q433 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q432 q260 q353
     have q434 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q419 _ _ _ q420 q306 q433
     have q435 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q418 q434
     have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q436
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q437
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q438
     have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ q439
     let q441 := q405 + q416
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q440
     let q443 := q371 + (q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q412
     have q444 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q443 + q441) (q413 + q441) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q442
     have q445 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q444 q418
     have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q54 _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q53 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q443 _ q447
     have q449 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q40
     let q451 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q37
     have q453 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q37
     have q458 := fun (q450 : 0 < q451) => have q456 := (fun (q452 : q37 ≤ 0) => have q454 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q453 q452 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q454 q450 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q456 :)
     let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q451
     let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q37
     let q466 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q21 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q60
     let q467 := q122 + q460 + q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q467 (q461 + q460 + q466) q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q122 q461 q460 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q37)))
     have q469 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q467 (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q451 + q466) q451 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q466 q451
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q460 _ q122 q451 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q451)))
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q21
     have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q60) _ q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q451) _ q472
     have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q451) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q254 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q60))
     have q484 := fun (q459 : q460 = q461) (q462 : q60 = q21) (q463 : q60 ≤ q37) (q464 : 0 < q21) => have q470 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q468 q469 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q459) :);
       have q475 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q473 q474 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q462) :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q470 q475 :);
       have q477 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q122 q461 _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q37))) q463 :); have q482 := (fun (q465 : q451 ≤ 0) => have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q466 q451
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q460 _ q461 q451 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q451))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q465 :);
       have q479 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q466 _ q21 q472) q464) q478 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q477 q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q476 q480 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q481 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q482 :)
     have q485 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q37
     have q486 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q484 q485 q260 q353 q306
     have q487 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q458 q486
     let q494 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q40
     let q495 := q494 + q122
     let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q51
     let q497 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q21 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q60)
     let q498 := q494 + q461
     let q499 := q498 + q497
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q495 + q497) q499 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q122 q461 _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q37)))
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q60) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q51)
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q21) _ q501
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q502
     have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q60
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q51) _ q505
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q507
     let q513 := q494 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q37
     have q514 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q513 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q254 q51 q501)
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q37) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q40)
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q254 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q60)) _ q515
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q37 + (q254 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q60)))
     have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q21
     have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q60) _ q519
     have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q37) _ q520
     have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q37
     have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q494 _ q523
     have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q497 _ q524
     have q526 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q513 + q497) q499 q37 q525
     have q533 := fun (q488 : q51 = q461) (q489 : q60 = q21) (q490 : q60 ≤ q37) (q491 : q51 ≤ q40) (q492 : 0 < q21) => have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q503
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q488) :); have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q495 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q254 _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q21))) q508 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q489) :);
       have q510 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q508 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q495 _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q122 _ q494 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q37))) q490 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q509 q510 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q504 q511 :);
       have q517 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q514 q516 q491 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q518 q521 q492 :); have q531 := (fun
       (q493 : q40 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q37) => have q527 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q513 _ q497 q40 q515) q526 q493 :);
       have q528 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q522 q527 :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q517 q528 :); have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q512 q529 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q530 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q531 :)
     have q534 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q533 q128 q260 q353 q368 q306
     have q535 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q37) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q37 _ q420 6) _ _ _ q449 q487 q534
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q445 q448 q535
     have q537 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q435 q536
     have q538 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q407 q537
     have q539 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q45
     have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q539
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q52 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q40) + q53)) _ q540
     have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q416 _ q541
     have q543 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q443 _ q542
     have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q545 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q544
     have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q545
     have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q546
     have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ q547
     let q549 := q50 + (q52 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q40) + q53))
     let q550 := q549 + q416
     have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q550 _ q548
     let q552 := q371 + (q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q412
     have q553 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1 (q443 + q550) (q552 + q550) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q551
     have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q549 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q344 _ q67 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q135 q59 q343 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q58)))
     have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q554
     have q556 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q555
     have q557 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q29
     have q558 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q57
     have q559 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q558 1
     have q567 := fun (q560 : 0 < q30) (q561 : 0 ≤ q27) => have q565 := (fun (q562 : q29 ≤ 0) => have q563 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q562 q561 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q563 q560 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q565 :)
     have q568 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q36 50
     have q569 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q568 q367
     have q570 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q380 q569
     let q573 : ℝ := Nat.cast (ParamV.d u)
     let q574 := q573 + 1
     let q579 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q57
     let q580 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q29
     have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q574
     have q582 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q581
     have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q573) _ q582
     have q584 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q580 _ q583
     have q585 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q573
     have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + q579) _ q585
     have q587 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q580 _ q586
     have q588 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q29) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
     have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + q579)) _ q588
     have q590 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q587 q589
     have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q57)
     have q594 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q573) _ q593
     have q595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q29) _ q594
     have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q57)) _ q588
     have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q573
     have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q57) _ q600
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q580 _ q601
     have q604 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q580 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + q579)))
       (q580 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q57))) q57 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q580 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q57 q593))
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q29)
     have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q574 + q579)) _ q605
     have q613 := fun (q572 : q574 = q574) (q575 : q573 = q57) (q576 : 1 ≤ q573) (q577 : q29 ≤ q574) => have q591 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q572 :);
       have q592 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q590 q591 :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q575 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q573 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q573 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 q573))) q595 q596 :);
       have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q592 q597 :); have q603 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q599 q602 q576 :); have q611 := (fun (q578 : q579 < q29) =>
       have q607 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q604 q606 q578 :); have q608 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q607 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q29 q574 q606 q584 q577) :);
       have q609 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q603 q608 :); have q610 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q598 q609 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q610 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q611 :)
     have q614 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q574
     have q615 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q573
     have q616 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
     have q617 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q618 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q195 q617
     have q619 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
     have q620 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q618 q619
     have q621 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q616 q620
     have q622 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q615 q621
     have q623 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q622 (ParamV.d_real u)
     have q624 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q615
     have q628 := OAI.NumberTheory.HeckeWeil.Money.Translate.nadd (ParamV.d u) 1
     have q629 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 q615 q294
     have q630 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q628 q629
     have q631 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q201 q630
     have q632 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q631 small
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q54 _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q53 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     let q637 := q59 + q343 + q67
     have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q637 _ q636
     let q639 := q38 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q370 + q639 + q412
     have q641 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q640 _ q638
     have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q371 q639 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q370 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     let q643 := q549 + q637
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q642
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q641 q644
     have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q646
     have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q647
     have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q648
     have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ q649
     have q651 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q650
     let q652 := q552 + q643
     have q653 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q652 (q371 + q639 + q412 + q643) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q651
     have q654 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q653
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q645 q654
     let q656 := q56 + q637
     have q657 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q640 + q656) q652 (log q40 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q655
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q72 q639 q40 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q370 _ _ q40
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874494267 1733 q40)))
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q656 _ q658
     let q666 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q21 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q60)
     let q667 := q498 + q666
     have q668 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q495 + q666) q667 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q495 q498 _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q122 q461 q494 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q37)))
     have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q60
     have q671 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q51) _ q670
     have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q671
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q495 _ q672
     let q678 := q494 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q37
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q60) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q51)
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q679
     have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q678 _ q680
     have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q37) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q40)
     have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q254 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q60)) _ q682
     have q685 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q37 + (q254 + (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q60)))
     have q686 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q21
     have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q496 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q60) _ q686
     have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q40 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q37) _ q687
     have q690 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q37
     have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q494 _ q690
     have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q666 _ q691
     have q693 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q678 + q666) q667 q37 q692
     have q700 := fun (q660 : q51 = q461) (q661 : q60 = q21) (q662 : q60 ≤ q37) (q663 : q51 ≤ q40) (q664 : 0 < q21) => have q669 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q668
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q666 _ q495 q51 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q51 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q496 _ _ q51 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q51))))
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q660) :); have q674 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q495 q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q254 _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q21))) q673 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q661) :);
       have q675 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q673 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q495 _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q122 _ q494 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q37))) q662 :); have q676 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q674 q675 :); have q677 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q669 q676 :);
       have q684 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q681 q683 q663 :); have q689 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q685 q688 q664 :); have q698 := (fun
       (q665 : q40 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q37) => have q694 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q678 _ q666 q40 q682) q693 q665 :);
       have q695 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q689 q694 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q684 q695 :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q677 q696 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q697 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q698 :)
     have q701 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q700 q128 q260 q353 q368 q306
     have q702 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q37) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q37 _ q420 5) _ _ _ q449 q487 q701
     have q703 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q449 128 q702
     have q704 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q657 q659 q703
     let q705 := q72 + q639
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q34 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q376 q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q24 _ q170)))
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q656 _ q706
     have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q708
     have q710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q709
     have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q72 _ q710
     have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q711
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q656 _ q712
     have q714 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q705 + q35 + q656) (q73 + q656) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q713
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q67 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q343 q62 q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q61 _ q267)))
     have q716 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ q715
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q714 q716
     have q718 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q719 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q718 2
     let q735 := OAI.NumberTheory.HeckeWeil.Money.scale 1575663600 q21
     let q736 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q735
     let q737 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q23 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25
     let q738 := q736 + q737
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35448000 q40
     let q740 := OAI.NumberTheory.HeckeWeil.Money.scale 1575663600 q37
     have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q740 _ q739
     have q742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q741
     have q743 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q738 _ q742
     let q744 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q31
     let q745 := q744 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q45
     let q746 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q28 + q745
     let q747 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q48
     let q748 := OAI.NumberTheory.HeckeWeil.Money.scale 15756636 q51
     let q749 := q747 + q748
     let q750 := OAI.NumberTheory.HeckeWeil.Money.scale 1575663600 q60
     let q751 := q749 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q58 + q750)
     let q752 := q746 + q751
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q743
     let q754 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q40 + q740)
     let q755 := OAI.NumberTheory.HeckeWeil.Money.scale 35448000 q40 + q740
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 2000 (q754 + q738 + q752) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q755 + q738 + q752) q40 q753
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q754 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q737 _ q736 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ q23
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q23)))
     have q758 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q757
     have q760 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q25
     have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q23) _ q760
     have q762 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q736 _ q761
     have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q754 _ q762
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q763
     let q765 := q736 + (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q23 + q90)
     have q766 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15951600 q40
     have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q740 _ q766
     have q768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q767
     have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q765 _ q768
     have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q769
     let q771 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15951600 q40 + q740) + q765
     have q772 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 900 (q754 + q765 + q752) (q771 + q752) q40 q770
     have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q771 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ q746 q751 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q745 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q28)))
     have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15951600 1967364 q40
     have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q740 _ q776
     have q778 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q777
     have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q765 _ q778
     let q780 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28 + q745
     let q781 := q780 + q751
     have q782 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q781 _ q779
     let q783 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 17918964 q40 + q740) + q765 + q781
     have q784 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 111 (q771 + q781) q783 q40 q782
     have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1575663600 q37
     have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17918964 q40) _ q789
     have q791 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q790
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q765 _ q791
     have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q781 _ q792
     let q794 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 17918964 q40 + q122) + q765
     have q795 := OAI.NumberTheory.HeckeWeil.Money.payScale 15756636 100 (q794 + q781) q783 q37 q793
     have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q58 + q750) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15756636 q748 _ q747 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 15756636 15756636 q51))
     have q797 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q796
     have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q794 _ q797
     have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q58
     have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q750 _ q800
     let q802 := OAI.NumberTheory.HeckeWeil.Money.scale 31513272 q51
     have q803 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q747 + q802) _ q801
     have q804 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q803
     have q805 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q794 _ q804
     have q806 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17918964 1772400 q40
     have q807 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _ q806
     have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q807
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q765 _ q808
     let q810 := q135 + q750
     let q811 := q780 + (q747 + q802 + q810)
     have q812 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q809
     let q813 := OAI.NumberTheory.HeckeWeil.Money.scale 19691364 q40 + q122
     let q814 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q813
     let q815 := q814 + q765
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 100 (q794 + q811) (q815 + q811) q40 q812
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q810 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q186 q747 q802 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q48)))
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q815 _ q820
     let q822 := q186 + q802
     let q823 := q822 + q810
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q31
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q45) _ q824
     have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28) _ q825
     have q827 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q823 _ q826
     let q828 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q23 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25
     let q829 := q814 + (q736 + q828)
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q827
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q815 _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q765 _ q814 q25 q762)) q830
     have q833 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q45
     have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q744 _ q833
     have q835 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q28) _ q834
     have q836 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q823 _ q835
     have q837 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q836
     have q838 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q28
     have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q744 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q45) _ q838
     have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q823 _ q839
     have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q840
     have q842 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q837 q841
     have q847 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q814 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1575663600 _ q736 q828 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q254 q735 _ q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1575663600 q21)))
     let q848 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q28 + (q744 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q45)
     let q849 := q848 + q823
     have q850 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q849 _ q847
     have q851 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q848 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q810 _ q822 q60 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q750 _ q135 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1575663600 1575663600 q60)))
     let q852 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q254 + q828
     let q853 := q814 + q852
     have q854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q853 _ q851
     let q856 := q848 + (q822 + (q135 + OAI.NumberTheory.HeckeWeil.Money.scale 3151327200 q60))
     have q857 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q856 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q814 q852 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q813 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
     let q858 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q813
     let q859 := q858 + q852 + q856
     have q860 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q859 (q853 + q856) 1 q857
     have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q862 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q254 _ q861
     have q863 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q828 _ q862
     have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q858 _ q863
     have q865 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q856 _ q864
     let q866 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q254
     let q867 := q866 + q828
     have q868 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q859 (q858 + q867 + q856) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q865
     have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q849 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1575663600 q858 _ q867 q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q813 _ _ q37
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q122 q740 _ q37 q789)))
     have q873 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q848 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15756636 _ q822 q810 q51 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15756636 q748 q802 q186 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 15756636 15756636 q51)))
     have q874 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 19691364 q40 + q740) + q867) _ q873
     have q875 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 19691364 15756636 q40
     have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q740 _ q875
     have q877 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q876
     have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q867 _ q877
     let q879 := q848 + (q186 + q748 + q810)
     have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q878
     have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q23
     have q885 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25) _ q884
     have q886 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q866 _ q885
     let q887 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q755
     have q888 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q887 _ q886
     have q889 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q879 _ q888
     have q890 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q848 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ q749 q810 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q186 q747 q748 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q48)))
     have q891 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q887 + (q866 + q737)) _ q890
     have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q887 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1575663600 q866 _ q737 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q254 q735 _ q21
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1575663600 q21)))
     let q894 := q749 + q810
     have q895 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q848 + q894) _ q893
     have q898 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q899 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q735 _ q898
     have q900 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q737 _ q899
     have q901 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q887 _ q900
     let q902 := q746 + q894
     have q903 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q902 _ q901
     let q904 := q887 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q735 + q737)
     let q905 := q887 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q735 + q737)
     have q906 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q904 + q902) (q905 + q902) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q903
     have q907 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q746 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q810 _ q749 q58 q801)
     have q908 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q905 _ q907
     have q909 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q906 q908
     have q911 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q887 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 q736 _ q737 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q735 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
     have q912 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ q911
     have q913 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q887 + q738 + q752) (q905 + q752) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q912
     have q914 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q887 _ q738 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q755 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
     have q922 := fun (q720 : q23 = OAI.NumberTheory.HeckeWeil.Money.scale 2000 q40) (q721 : q25 = OAI.NumberTheory.HeckeWeil.Money.scale 900 q40) (q722 : q28 = OAI.NumberTheory.HeckeWeil.Money.scale 111 q40) (q723 : q51 = q461)
       (q724 : q58 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q40) (q725 : q48 = q25 + q31) (q726 : q31 = q45 + q28) (q727 : q60 = q21) (q728 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q729 : q60 ≤ q37) (q730 : q51 ≤ q40) (q731 : q23 < q48) (q732 : 0 < q21) (q733 : q45 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q58) => have q759 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q756 q758 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q720) :);
       have q773 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q721 :); have q774 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q764 q772 q773 :); have q785 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q722 :);
       have q786 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q775 q784 q785 :); have q787 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q774 q786 :); have q788 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q759 q787 :);
       have q799 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q795 q798 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q723) :); have q817 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q724 :);
       have q818 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q805 q816 q817 :); have q819 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q799 q818 :); have q832 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q821 q831
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q48 _ q725) :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q830 q842 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q31 _ q726) :);
       have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q832 q843 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q819 q844 :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q788 q845 :);
       have q855 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q850 q854 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q727) :); have q869 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q860 q868 q728 :);
       have q870 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q855 q869 :); have q872 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1575663600 q849 q856 _ q60 q851) q871 q729 :);
       have q881 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q874 q880 q730 :); have q882 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q872 q881 :); have q883 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q870 q882 :);
       have q892 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q889 q891 q731 :); have q896 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1575663600 _) q895 q732 :);
       have q897 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q892 q896 :); have q910 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ _ q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q746 q848 q894 q45 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q745 _ _ q45 q834))) q909 q733 :); have q920 := (fun (q734 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q915 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q913 q914 q734 :); have q916 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q910 q915 :);
       have q917 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q897 q916 :); have q918 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q883 q917 :); have q919 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q846 q918 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q919 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q920 :)
     have q931 := fun (q19 : (¬ParamV.P u ^ 111 * (Nat.cast (Nat.card ι) * ParamV.P u ^ 900) ≤ ParamV.P u ^ Param.A :)) => have q220 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q219 q19 :);
       have q221 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q220 :); have q222 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q193 q221 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q222 :);
       have q224 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q223 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q192 q224 :); have q246 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q244 q222 q245 :);
       have q247 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q246 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q247 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q236 q248 :);
       have q262 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q249 q261 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q225 q262 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q181 q263 :);
       have q265 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q264 :); have q395 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q393 q246 q394 :); have q396 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q385 q395 :);
       have q397 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2000 q396 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q397 q221 :);
       have q399 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q374 q377 q398 :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q369 q399 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q354 q400 :);
       have q402 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q334 q401 :); have q571 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q567 q246 q570 :); have q625 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q396 :);
       have q626 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q625 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q623) :); have q627 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q624 q626 :);
       have q633 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q613 q614 q623 q627 q632 :); have q634 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q557 _ q579 _ q559 q571 q633 :);
       have q635 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q543 q556 q634 :);
       have q923 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q922 q81 q99 q117 q128 q142 q223 q247 q260 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q353 q368 q398 q306 q634 :);
       have q924 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q719 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q923 :); have q925 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q707 q717 q924 :);
       have q926 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q704 q925 :); have q927 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q635 q926 :); have q928 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q538 q927 :);
       have q929 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q402 q928 :); have q930 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q265 q929 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q930 :)
     have q932 := Eq.mpr (id q17) (Eq.mpr (id q18) (Classical.byContradiction q931))
     have q933 := le_trans q12 (Eq.mpr (id q14) (Eq.mpr (id q16) q932))
     exact Eq.mpr (id q2) (Eq.mpr (id q4) q933))

end Light

open Spec (above)
open Seed (Often)

variable [IsGalois ℚ K] {B : ArenaV u K} {M : Type}

set_option maxHeartbeats 4000000 in
lemma event (S : SwitchV B M)
    (sh : FinEmb K B.p → M → u.Γ) (tag : VPlace K B.p → M → u.Γ)
    {f g : Pad B.p → Prop}
    (hf : Often K (1 - (u.P ^ 100)⁻¹) f)
    (hg : Often K u.f g)
    (h : ∀ (e : Pad B.p) (σ : Gal(K/ℚ)), f e → g e → f ((above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev, S.Realizes ev sh tag := by
  have ev : Often K (2 * u.P / u.X ^ 60)⁻¹ (fun e => f e ∧ g e) :=
    (Spec.both hf hg).imp (by (set_option backward.isDefEq.respectTransparency false in
                               have q1 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 := ParamV.X u ^ 60
                               have q4 := @le_sub_iff_add_le _ _ _ (@covariant_swap_add_of_covariant_add _ _ _ q1) ((2 * ParamV.P u / q3)⁻¹) ((ParamV.P u ^ 100)⁻¹ :) (ParamV.f u)
                               have q5 := id (@congrArg _ Prop _ _ (fun _a => _a) (propext q4))
                               let q7 : ℝ := Nat.cast u.base.t
                               let q8 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q7
                               let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q8
                               let q10 := q9 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)
                               let q11 := log (ParamV.P u)⁻¹
                               let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q11
                               let q13 : ℝ := Nat.cast (Param.r u.base)
                               let q14 := q13 ^ 60
                               let q15 := log q14
                               let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q15
                               let q17 := (ParamV.P u)⁻¹ * q14
                               let q18 := log q17
                               let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q18
                               let q20 := q16 + q19
                               let q21 := q12 + q20
                               let q22 := q10 + q21
                               let q23 := log q13
                               let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q23
                               let q25 := q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q26 := log (ParamV.P u)
                               have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q26
                               have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q27
                               have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q28
                               have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q29
                               let q31 := log (ParamV.P u ^ 100)
                               let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q31
                               let q33 := (ParamV.P u ^ 100)⁻¹
                               let q34 := log q33
                               let q35 := q32 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q34
                               let q36 := log (q13 ^ 100)
                               let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q36
                               let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q23)
                               let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q26) + q38
                               let q40 := q37 + q39
                               let q41 := q35 + q40
                               let q42 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q7)
                               let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q42
                               let q44 := q43 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q45 := log q8
                               let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q45
                               let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q7)
                               let q48 := q47 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                               let q49 := q46 + q48
                               let q50 := q44 + q49
                               let q51 := q41 + q50
                               have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q30
                               have q53 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q52
                               let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 859212976475369620245020883765214733926399999999999999999999999999999999999999999999999999999999992700401500017731824676780978213540489276162048 q26
                               let q55 := q54 + q25
                               have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q21 _ q10 q11
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q12 _ q20 q11
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q11)))
                               have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q56
                               have q58 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_inv (ParamV.P u))
                               have q59 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q57 q58
                               let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q11
                               let q61 := q10 + (q60 + q20)
                               have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995663604851495682272085216422701113161946234880 _ q25 q54 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995663604851495682272085216422701113161946234880 _ q24 _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 84219885812932269707185215339362632335359999999999999999999999999999999999999999999999999999999999284494800496787574894060709745683671721128581900 510423550381407695195061911147652317183999999999999999999999999999999999999999999999999999999999995663604851495682272085216422701113161946234880 q23)))
                               have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q62
                               let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 84219885812932269707185215339362632335359999999999999999999999999999999999999999999999999999999999284494800496787574894060709745683671721128581900 q23 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q65 := q54 + q64
                               have q66 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 60
                                 (q65 + q61 + q51) (q55 + q61 + q51) q23 q63
                               have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q20 _ q60 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q16 _ q19 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q15)))
                               have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q67
                               have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q68
                               have q70 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q13 60
                               have q71 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q69 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q70)
                               have q72 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q59 q71
                               let q73 := q60 + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q15 + q19)
                               let q74 := q10 + q73
                               have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 _ q54 q64 q26
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 _ _ _ q26
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 q26)))
                               have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q75
                               let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q26
                               let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q77
                               let q79 := q78 + q64 + q74
                               have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 100
                                 (q79 + q51) (q65 + q74 + q51) q26 q76
                               have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q35 _ q40 q31
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q32 _ _ q31
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q31)))
                               have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q81
                               have q83 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
                               have q84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q82 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q83)
                               have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q34
                               have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q31) _ q85
                               have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q86
                               have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q87
                               have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q88
                               have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q31
                               let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
                               have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q90
                               have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q92
                               have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q93
                               have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q94
                               have q96 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q95
                               have q97 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv (ParamV.P u ^ 100 :))
                               have q98 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q96 q97
                               have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 84219885812932269707185215339362632335359999999999999999999999999999999999999999999999999999999999284494800496787574894060709745683671721128581900 _ q64 q78 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 84219885812932269707185215339362632335359999999999999999999999999999999999999999999999999999999999284494800496787574894060709745683671721128581900 _ _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 84219885812932269707185215339362632335359999999999999999999999999999999999999999999999999999999999284494800496787574894060709745683671721128581900 q23)))
                               let q100 := q32 + q91
                               let q101 := q100 + q40
                               let q102 := q101 + q50
                               have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q99
                               let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
                               let q105 := q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q106 := q78 + q105 + q74
                               have q107 := OAI.NumberTheory.HeckeWeil.Money.payScale 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 100
                                 (q106 + q102) (q79 + q102) q23 q103
                               have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q40 _ q100 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q37 _ q39 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q36)))
                               have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q108
                               have q110 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q13 100
                               have q111 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q109 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q110)
                               have q112 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q98 q111
                               have q113 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q84 q112
                               have q114 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q72 q113
                               have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q78 q105 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q77 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                               let q116 := q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 1684397716258645394143704306787252646707199999999999999999999999999999999999999999999999999999999985689896009935751497881214194913673434422571638 q36 + q39)
                               let q117 := q116 + q50
                               have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q115
                               let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q77
                               let q120 := q119 + q105
                               let q121 := q120 + q74
                               let q122 := q121 + q117
                               have q123 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q122
                                 (q106 + q117) 1 q118
                               have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                               have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q124
                               have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q125
                               have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q126
                               have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q127
                               have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q128
                               have q130 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q122 (q119 + (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q74 + q117)
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q129
                               have q131 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q130 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                               have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q48 _ q46 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q47 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                               have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q132
                               have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q133
                               have q135 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q134 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                               have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q131 q135
                               have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q10 _ q73 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q9 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                               let q138 := q46 + (q47 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                               let q139 := q116 + (q44 + q138)
                               have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q137
                               have q141 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                               have q142 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q140 q141
                               have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q8
                               have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q143
                               have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q144
                               have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q145
                               have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q146
                               have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q44 _ q138 q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q43 _ _ q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q42)))
                               let q149 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                               let q150 := q149 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)
                               have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q120 + (q150 + q73)) _ q148
                               have q152 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q7 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                               have q154 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q152 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q153)
                               have q155 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q147 q151 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q154)
                               have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q21 _ q150 q11
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q12 q60 q20 q11
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q11)))
                               let q157 := OAI.NumberTheory.HeckeWeil.Money.scale 169460618726627354804760554501020569305087999999999999999999999999999999999999999999999999999999998560316810696566514332291852336769569766149633560 q42
                               let q158 := q157 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q159 := q116 + (q158 + q138)
                               have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q156
                               have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q20 _ q60 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q16 _ q19 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q15)))
                               have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q161
                               have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q162
                               have q164 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q160 q163
                               have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q20 _ q12 q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q19 _ q16 q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q18)))
                               have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q165
                               have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q166
                               have q168 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u)
                               have q169 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q7 q153
                               have q170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13
                               have q171 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                               have q172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q171 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)))
                               have q173 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q170 q172
                               have q174 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q173 (Param.r_eq u.base)
                               have q175 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q169 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q174)
                               have q176 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q175
                               have q177 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                               have q178 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q177 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ q170 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q13 99))
                               have q179 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                               have q180 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q178 q179
                               have q181 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q180 (@And.left _ _ (@ParamV.P_bounds u))
                               have q182 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q176 q181
                               have q183 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q168 q182
                               have q184 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 60 q175
                               have q185 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q183 q184
                               have q186 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q185
                               have q187 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q167 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q186)
                               have q188 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q155 q187
                               have q189 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q142 q188
                               have q190 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q189
                               have q191 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q114 q190
                               have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q192
                               have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q46 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log
                                 (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q193
                               have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q194
                               let q196 := q150 + (q12 + (q16 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q18))
                               let q197 := q120 + q196
                               have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q195
                               have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log q7)
                               have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q199
                               have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q200
                               have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q201
                               have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q202
                               have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q203
                               have q205 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q198 q204
                               let q206 := q157 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q45
                               have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q207
                               have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q206 _ q208
                               have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q209
                               have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q210
                               have q221 := fun (q212 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                 (q213 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                 have q215 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q212 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q213 :); have q219 := (fun (q214 : log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q217 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q216 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q214) :);
                                 have q218 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q215 q217 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q218 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q219 :)
                               have q222 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q221 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                               have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                               have q224 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                               have q225 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                               have q226 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                               have q227 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q226 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                               have q228 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q224 q227
                               have q229 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q228 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                               have q230 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q223 q229
                               have q231 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q230
                               have q232 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q231 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
                               have q233 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q232 (Param.t_big u.base)
                               have q234 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q233
                               have q235 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q222 q234
                               have q236 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q235
                               have q237 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q205 q211 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q236)
                               have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q238
                               have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q239
                               have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q240
                               have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _ q241
                               let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q45
                               let q244 := q116 + (q206 + (q243 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q7) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                               have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q242
                               let q246 := q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q247 := q119 + q246 + q196 + q244
                               have q248 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q247
                                 (q197 + q244) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q245
                               have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q119 _ q246 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q77 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
                               have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q249
                               let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q77
                               let q252 := q251 + q246 + q196
                               have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q247
                                 (q252 + q244) 1 q250
                               have q254 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q248 q253 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                               have q255 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q237 q254
                               have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                               have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q7)) _ q256
                               have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q257
                               have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q206 _ q258
                               have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q259
                               have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q260
                               have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q206 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q48 q243 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q47 _ _ q199)))
                               have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q262
                               have q264 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q261 q263 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q7 (@exp_pos _) q233)
                               have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q42
                               have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q265
                               have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q243 + q48) _ q266
                               have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q267
                               have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q268
                               have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q246 _ q251 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q104 q24 _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q23)))
                               let q271 := q43 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               let q272 := q271 + (q243 + q48)
                               have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q116 + q272) _ q270
                               have q274 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q169 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q174)
                               have q275 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q273 q274
                               have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q40 _ q100 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q37 _ q39 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q36)))
                               let q277 := q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q251 + q277 + q196) _ q276
                               have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q251 _ q277 q26
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q77 _ _ q26
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 842198858129322697071852153393626323353599999999999999999999999999999999999999999999999999999999992844948004967875748940607097456836717211285819 q26)))
                               let q280 := q101 + q272
                               have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q279
                               have q282 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q176 q181
                               have q283 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q278 q281 q282
                               have q284 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q275 q283
                               have q285 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q264 q284
                               have q286 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q255 q285
                               let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243723067 q26
                               let q288 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q287
                               let q289 := q288 + q277
                               have q290 := OAI.NumberTheory.HeckeWeil.Money.payZero 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780
                                 (q289 + q196 + q280)
                               have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q196 _ q289 q8
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 84730309363313677402380277250510284652543999999999999999999999999999999999999999999999999999999999280158405348283257166145926168384784883074816780 q150 _ _ q8 q144))
                               have q292 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q290 q291 q235
                               let q293 := q9 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)
                               have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q293 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q20 _ q12 q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q19 _ q16 q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q18)))
                               have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q289 _ q294
                               have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q295
                               have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q297
                               have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q298
                               have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q299
                               let q301 := q293 + q21
                               have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q300
                               have q303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q280 _ q302
                               let q304 := q288 + (q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q301
                               have q305 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1
                                 (q289 + q301 + q280) (q304 + q280) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q303
                               have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q91 _ q32 q34 q85)
                               have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ q306
                               have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q304 _ q307
                               have q309 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q305 q308
                               have q310 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
                               have q311 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q33
                               have q312 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q311 1
                               let q314 := q14⁻¹ * ParamV.P u
                               let q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q314
                               let q316 := q315⁻¹
                               let q317 := q316 + q33
                               let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q316
                               let q322 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q33
                               have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q317 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q17) _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q320 _ q322 q316 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q316))
                               have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q316) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q33)
                               have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q317 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q17) _ q324
                               have q326 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q323 q325
                               have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q317) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q17)
                               have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q316 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q33) _ q329
                               have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q317
                               have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q17) _ q331
                               have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q316 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q33) _ q332
                               let q336 := q320 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q33
                               let q337 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q317
                               let q338 := q337 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                               have q339 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q336 + q338) (OAI.NumberTheory.HeckeWeil.Money.scale 4 q316 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q33 + q338) q316
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q316 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q320 _ _ q316 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q316)))
                               have q346 := fun (q313 : q317 = q317) (q318 : q17 < q317) (q319 : q320 ≤ q17) => have q327 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q313 :);
                                 have q328 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q317 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q317
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q317))) q326 q327 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q330 q333 q318 :);
                                 have q335 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q328 q334 :); have q340 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q339 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q338 _ q336 q17
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q337 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17))) q319 :); have q344 := (fun (q321 : q322 ≤ q17) =>
                                 have q341 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q336 _ q33
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q322 _ q320 q33 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q33)))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q17
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q337 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q17))) q321 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q340 q341 :);
                                 have q343 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q335 q342 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q343 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q344 :)
                               have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q317
                               have q348 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (2 * ParamV.P u) q3
                               have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                               have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q349 q179
                               have q351 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 60
                               have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ q351 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q14
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ q170 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 59)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q13 59))
                               have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q352
                               have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q350 q353
                               have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q354 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q315 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ _)
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q314 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)))
                               have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q348 q355
                               have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q356
                               have q358 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
                               have q359 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                               have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q179 q359
                               have q361 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
                               have q362 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q360 q361
                               have q363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q358 q362
                               have q364 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q363
                               have q365 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q357 q364
                               have q366 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q3 (ParamV.P u)
                               have q367 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q366 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q14 _ _ q352
                                 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 _))
                               have q368 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.f u) _ _ q365 q367
                               let q372 := log q316
                               let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q372
                               have q379 := fun (q371 : q373 ≤ q18) (q374 : 0 < q17) => have q377 := (fun (q375 : q17 < q320) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ q17 q18 q310 _ q320 q373 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q316 q372
                                 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q316) 1) q374 q375) q371 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q377 :)
                               let q381 := q11 + q15
                               let q383 := log q315
                               let q384 := log q314
                               let q386 := log q14⁻¹
                               let q391 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q18
                               let q392 := q391 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q386
                               let q393 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q384
                               let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q383
                               let q395 := q392 + (q393 + (q394 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q372))
                               have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26)
                               let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q15
                               have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q396
                               have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q398
                               have q400 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q399
                               have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
                               have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q401
                               have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q402
                               have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)
                               have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q405
                               have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q406
                               have q408 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q407
                               let q409 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q15
                               let q410 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q409
                               have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q393 + (q394 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q372)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q391 q386
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q386))
                               have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q411
                               let q414 := q391 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q386
                               have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q393 q372 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q394 q372
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q372)))
                               have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q415
                               have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q383
                               let q418 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q372
                               have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q417
                               have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q393 _ q419
                               have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ q420
                               have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q421
                               have q423 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q422
                               let q427 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q26
                               let q428 := q427 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               let q429 := q428 + q409
                               let q430 := q393 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q383 + q418)
                               have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q430 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q391 q386 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q386))
                               have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q429 _ q431
                               have q433 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q432 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q429 q410 _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q428 _ q409 q26 q396))
                               have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q429 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q430 _ q392 q384 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q393 _ _ q384
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q384)))
                               have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q392 + q430) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q428 q409 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q427 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
                               have q437 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q434
                               let q440 := q427 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               let q441 := q440 + q397
                               have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q386) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q18)
                               have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q393 + (q394 + q418)) _ q442
                               have q444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q443
                               have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q446
                               have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q447
                               let q449 := q392 + (q393 + (q394 + q418))
                               have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q449 _ q448
                               let q451 := q428 + q397
                               have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (q441 + q449) (q451 + q449) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q450
                               have q453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q393 q372 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q418 _ q394 q372
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q372)))
                               have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q451 _ q453
                               have q455 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q452 q454
                               have q462 := fun (q380 : q18 = q381) (q382 : q383 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q384) (q385 : q384 = q386 + q26) (q387 : q372 = -q383) (q388 : q386 = -q15) (q389 : q11 = -q26) =>
                                 have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q400 q403 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q389) :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q408 q412
                                 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q386 _ q388) :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q423 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q372 _ q387) :);
                                 have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q413 q424 :); have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q404 q425 :);
                                 have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q433 q434 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q384 _ q385) :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q437
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q383 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q430 _ q392 q383 q420)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q383 _ q382) :);
                                 have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q435 q438 :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ q11 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q397 _ _ q11 q401)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q409 _ q15 q405))) q444 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q380) :); have q460 := (fun (q390 : q18 < q373) =>
                                 have q456 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q444 q455 q390 :); have q457 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q445 q456 :);
                                 have q458 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q439 q457 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q426 q458 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q459 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q460 :)
                               have q463 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q314
                               have q464 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q14) q184
                               have q465 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q464 q182
                               have q466 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q463 q465
                               have q467 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q466
                               have q468 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q465
                               have q469 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q462 q186 q467 q468 (log_inv q315) (log_inv q14) (log_inv (ParamV.P u))
                               have q470 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q379 q469 q185
                               have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q304 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q272 q41 q45
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q49 _ q271 q45
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q46 q243 q48 q45 q207)))
                               have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q39 _ q37 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q38 _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                               let q476 := q271 + q49
                               have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q476 _ q475
                               have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q304 _ q477
                               have q479 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q23
                               have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)
                               have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q23) _ q483
                               have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q23) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q149 q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42))
                               have q491 := fun (q480 : q42 = q8) (q481 : q42 ≤ q23) => have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q484 q485 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q480) :); have q489 := (fun
                                 (q482 : q23 < q8) => have q487 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q42 q23 q485 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q23)) q481) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q23 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q23)) q484 q482) :); have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q486 q487 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q488 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q489 :)
                               have q492 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q491 q154 q274
                               have q493 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) _ _ _ q479 q235 q492
                               have q494 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q478 q493
                               have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q497
                               have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q498
                               have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q499
                               have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q500
                               let q502 := q41 + q476
                               have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q501
                               let q504 := q288 + (q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q301
                               have q505 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q504 + q502) (q304 + q502) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q503
                               have q506 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q505 q478
                               have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q39 _ q37 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q38 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                               have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q476 _ q507
                               have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q504 _ q508
                               have q510 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q26
                               let q512 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q23
                               have q514 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q23
                               have q519 := fun (q511 : 0 < q512) => have q517 := (fun (q513 : q23 ≤ 0) => have q515 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q514 q513 :);
                                 (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q515 q511 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q517 :)
                               let q521 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q512
                               let q522 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q23
                               let q527 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q8 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q42
                               let q528 := q104 + q521 + q527
                               have q529 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q528 (q522 + q521 + q527) q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q104 q522 q521 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23)))
                               have q530 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q528 (q104 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q512 + q527) q512 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q527 q512
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q521 _ q104 q512 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q512)))
                               have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8
                               have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q42) _ q532
                               have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q104 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q512) _ q533
                               have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q104 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q512) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q149 q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q42))
                               have q545 := fun (q520 : q521 = q522) (q523 : q42 = q8) (q524 : q42 ≤ q23) (q525 : 0 < q8) => have q531 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 q530
                                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q520) :); have q536 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q535 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q523) :);
                                 have q537 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q531 q536 :); have q538 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q104 q522 _ q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23))) q524 :); have q543 := (fun (q526 : q512 ≤ 0) =>
                                 have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q527 q512 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q521 _ q522 q512
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q512))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q526 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q527 _ q8 q533) q525) q539 :);
                                 have q541 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q538 q540 :); have q542 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q537 q541 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q542 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q543 :)
                               have q546 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q23
                               have q547 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q545 q546 q154 q274 q235
                               have q548 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q519 q547
                               let q555 := q427 + q104
                               let q556 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q36
                               let q557 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q8 + (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q42)
                               let q558 := q427 + q522
                               let q559 := q558 + q557
                               have q560 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q555 + q557) q559 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q104 q522 q427 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23)))
                               have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)
                               have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q8) _ q561
                               have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q562
                               have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q42
                               have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q36) _ q565
                               have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q566
                               have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q567
                               have q573 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q23 + (q149 + (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q42)))
                               have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q8)
                               have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q23) _ q574
                               let q577 := q427 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q23
                               have q578 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q577 + q557) q559 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 64 _ q558 q557 q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 64 _ q522 q427 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q23)))
                               have q585 := fun (q549 : q36 = q522) (q550 : q42 = q8) (q551 : q42 ≤ q23) (q552 : q36 ≤ q26) (q553 : 0 < q8) => have q564 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q563
                                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q549) :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q555 q8
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q149 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q8))) q568 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q550) :);
                                 have q570 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q568 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q555 _ _ q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q104 _ q427 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q23))) q551 :); have q571 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q569 q570 :);
                                 have q572 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q564 q571 :); have q576 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q573 q575 q553 :); have q583 := (fun
                                 (q554 : q26 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q23) => have q579 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q557 q26
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q427 _ _ q26 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))) q578 q554 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q576 q579 :);
                                 have q581 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q36 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q149 q36 q561)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q427 _ _ q26
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))) q552) q580 :); have q582 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q572 q581 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q582 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q583 :)
                               have q586 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q585 q110 q154 q274 q282 q235
                               have q587 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q23) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q23 _ q479 6) _ _ _ q510 q548 q586
                               have q588 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q506 q509 q587
                               let q589 := q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                               have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                               have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q287 _ q590
                               have q592 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q589 _ q591
                               have q593 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q592
                               let q594 := q35 + (q37 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q26) + q38)) + q476
                               have q595 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q594 _ q593
                               have q596 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q502 _ _ _ q508) q595
                               have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q597
                               have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q598
                               have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q599
                               have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q600
                               have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q594 _ q601
                               let q603 := q504 + q594
                               have q604 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q603 (q288 + q589 + q301 + q594) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q602
                               have q605 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q604
                               have q606 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q596 q605
                               have q607 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q287 + q589 + q301 + q502) q603
                                 (log q26 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q606
                               have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243723067 1733 q26
                               have q609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q608
                               have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q589 _ q609
                               have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q610
                               have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q611
                               let q619 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q8 + (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q42)
                               let q620 := q558 + q619
                               have q621 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q555 + q619) q620 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q555 q558 _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q104 q522 q427 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23)))
                               have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q42
                               have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q36) _ q623
                               have q625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q624
                               have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q555 _ q625
                               let q631 := q427 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q23
                               have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)
                               have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q632
                               have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q633
                               have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q23) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26)
                               have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q149 + (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q42)) _ q635
                               have q638 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q23 + (q149 + (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q42)))
                               have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q556 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q42) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8)
                               have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q23) _ q639
                               have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q23
                               have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q642
                               have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q619 _ q643
                               have q645 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q631 + q619) q620 q23 q644
                               have q652 := fun (q613 : q36 = q522) (q614 : q42 = q8) (q615 : q42 ≤ q23) (q616 : q36 ≤ q26) (q617 : 0 < q8) => have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q621
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q619 _ q555 q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q556 _ _ q36
                                 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q613) :); have q627 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q555 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q149 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8))) q626
                                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q614) :); have q628 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q626 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q555 _ _ q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q104 _ q427 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q23))) q615 :); have q629 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q627 q628 :);
                                 have q630 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q622 q629 :); have q637 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q634 q636 q616 :);
                                 have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q638 q640 q617 :); have q650 := (fun (q618 : q26 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q23) =>
                                 have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ q619 q26 q635) q645 q618 :);
                                 have q647 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q641 q646 :); have q648 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q637 q647 :);
                                 have q649 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q630 q648 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q649 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q650 :)
                               have q653 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q652 q110 q154 q274 q282 q235
                               have q654 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q23) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q23 _ q479 5) _ _ _ q510 q548 q653
                               have q655 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q510 128 q654
                               have q656 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q607 q612 q655
                               have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                               have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q657
                               have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q658
                               let q660 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800 q26
                               let q661 := q660 + q589
                               have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q661 _ q659
                               have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q662
                               have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
                                 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q664
                               have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q665
                               have q667 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ q666
                               have q668 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q667
                               have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q668
                               let q670 := q660 + q25 + q22
                               have q671 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q661 + q22 + q502) (q670 + q502) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q669
                               have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q43 _ q192)
                               have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q672
                               have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q670 _ q673
                               have q675 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q671 q674
                               have q676 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q677 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q676 2
                               let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 176531040 q8
                               let q692 := q691 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11
                               let q693 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q692
                               have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772400 17724 q26
                               let q695 := OAI.NumberTheory.HeckeWeil.Money.scale 176531040 q23
                               have q696 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q695 _ q694
                               have q697 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q696
                               have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q693 _ q697
                               let q699 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q15
                               let q700 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q18 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q31
                               let q701 := q699 + q700
                               let q702 := OAI.NumberTheory.HeckeWeil.Money.scale 176531040 q42
                               let q703 := OAI.NumberTheory.HeckeWeil.Money.scale 1754676 q36 + q702
                               let q704 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q34 + q703
                               let q705 := q701 + q704
                               have q706 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ q698
                               have q707 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q706
                               let q708 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1790124 q26 + q695)
                               have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q11
                               have q710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q709
                               have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q710
                               have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ q711
                               have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ q712
                               let q715 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q691 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q11)
                               have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 175467600 1063440 q23
                               have q717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1790124 q26) _ q716
                               have q718 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q717
                               have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ q718
                               have q720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ q719
                               let q721 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1790124 q26 + OAI.NumberTheory.HeckeWeil.Money.scale 175467600 q23) + q715
                               have q722 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 60 (q721 + q705) (q708 + q715 + q705) q23 q720
                               have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q721 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q701 _ q704 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q699 _ q700 q15
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q15)))
                               have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 1772400 q26
                               have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 175467600 q23) _ q725
                               have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q726
                               have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ q727
                               let q729 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q15 + q700
                               let q730 := q729 + q704
                               have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q730 _ q728
                               let q732 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q26
                               let q733 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (q732 + OAI.NumberTheory.HeckeWeil.Money.scale 175467600 q23) + q715
                               have q734 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 100 (q733 + q730) (q721 + q730) q26 q731
                               have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q31
                               have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q18) _ q735
                               have q737 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q15) _ q736
                               have q738 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q704 _ q737
                               have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q733 _ q738
                               have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q18 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q31)) _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q91 _ q703 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q34))
                               have q744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q733 _ q743
                               have q747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 175467600 q104 _ q732 q23
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 175467600 q23))
                               have q748 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ q747
                               let q749 := q91 + q703
                               let q750 := q729 + q749
                               have q751 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q750 _ q748
                               let q752 := q732 + q104
                               let q753 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q752
                               let q754 := q753 + q715
                               have q755 := OAI.NumberTheory.HeckeWeil.Money.payScale 1754676 100 (q754 + q750) (q733 + q750) q23 q751
                               have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q729 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1754676 q703 _ q91 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1754676 _ _ q702 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1754676 1754676 q36)))
                               have q757 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q754 _ q756
                               have q759 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 176531040 q8
                               have q760 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q11) _ q759
                               have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q760
                               have q762 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q753 _ q761
                               let q763 := OAI.NumberTheory.HeckeWeil.Money.scale 3509352 q36
                               let q764 := q91 + (q763 + q702)
                               have q765 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q729 + q764) _ q762
                               have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q729 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 176531040 _ _ q91 q42 (@OAI.NumberTheory.HeckeWeil.Money.payRight 176531040 q702 _ q763 q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176531040 176531040 q42)))
                               let q767 := q753 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q149 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q11))
                               have q768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q767 _ q766
                               let q773 := q91 + (q763 + OAI.NumberTheory.HeckeWeil.Money.scale 353062080 q42)
                               have q774 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q709
                               have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q774
                               have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q753 _ q775
                               have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q701 + q773) _ q776
                               have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q699 _ q700 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q15))
                               have q779 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q767 _ q778
                               have q780 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q777 q779
                               have q781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q773 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q700 _ q699 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q18)))
                               let q782 := q149 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11
                               let q783 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q782
                               let q784 := q753 + q783
                               have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q784 _ q781
                               let q787 := q699 + (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q18 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q31)
                               let q788 := q787 + q773
                               have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q788 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q753 q783 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q752 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                               let q790 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q752
                               let q791 := q790 + q783 + q788
                               have q792 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q791 (q784 + q788) 1 q789
                               have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q788 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q783 _ q790 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q782 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 _)))
                               let q794 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q782
                               let q795 := q790 + q794
                               have q796 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q791 (q795 + q788) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q793
                               have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 176531040 _ _ q91 q42 (@OAI.NumberTheory.HeckeWeil.Money.payRight 176531040 q702 _ q763 q42
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176531040 176531040 q42)))
                               have q799 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q795 _ q798
                               have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 176531040 q23
                               have q801 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q732 _ q800
                               have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q801
                               have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q794 _ q802
                               have q804 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q787 + q764) _ q803
                               have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q787 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1754676 q703 _ q91 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1754676 _ q763 q702 q36
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1754676 1754676 q36)))
                               have q809 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q732 + q695) + q794) _ q808
                               have q810 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 1754676 q26
                               have q811 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q695 _ q810
                               have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q811
                               have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q794 _ q812
                               let q814 := q787 + q749
                               have q815 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q814 _ q813
                               have q817 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11) _ q759
                               have q818 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q817
                               let q819 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1772400 q26 + q695)
                               have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q819 _ q818
                               have q821 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q814 _ q820
                               have q824 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q700 _ q699 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ q18
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q18)))
                               let q825 := q819 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q692)
                               have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q825 _ q824
                               let q827 := q701 + q749
                               have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                               have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q692 _ q828
                               have q830 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q819 _ q829
                               have q831 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q827 _ q830
                               let q832 := q819 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q692)
                               have q833 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q825 + q827) (q832 + q827) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q831
                               have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q701 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q91 _ q703 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q34))
                               have q835 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q832 _ q834
                               have q836 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q833 q835
                               have q838 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q693 _ q819 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q692 _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
                               have q839 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q819 + q693 + q705) (q832 + q705) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q838
                               have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q819 _ q693 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
                               have q848 := fun (q678 : q11 = -q26) (q679 : q15 = OAI.NumberTheory.HeckeWeil.Money.scale 60 q23) (q680 : q31 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q26) (q681 : q34 = -q31) (q682 : q36 = q522)
                                 (q683 : q42 = q8) (q684 : q18 = q381) (q685 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                 (q686 : q42 ≤ q23) (q687 : q36 ≤ q26) (q688 : 0 < q8) (q689 : q18 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q34) =>
                                 have q714 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q707 q713 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q678) :); have q724 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q722 q723
                                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q679) :); have q740 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q734 q739 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q680) :);
                                 have q741 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q724 q740 :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q714 q741 :);
                                 have q745 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q681 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q744 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 17724 _ _ q31
                                 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q733 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q729 _ _ q31 q737))) q745 :);
                                 have q758 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q755 q757 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q682) :); have q769 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q765 q768
                                 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q683) :); have q770 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q758 q769 :); have q771 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q746 q770 :);
                                 have q772 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q742 q771 :); have q786 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q780 q785 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q684) :);
                                 have q797 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q792 q796 q685 :); have q805 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q799 q804 q686 :);
                                 have q806 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q797 q805 :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q786 q806 :);
                                 have q816 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q809 q815 q687 :); have q822 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                 (@OAI.NumberTheory.HeckeWeil.Money.payZero 176531040 _) q821 q688 :); have q823 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q816 q822 :);
                                 have q837 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q826 q836 q689 :); have q846 := (fun (q690 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q841 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q839 q840 q690 :);
                                 have q842 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q837 q841 :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q823 q842 :);
                                 have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q807 q843 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q772 q844 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q845 :) :);
                                 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q846 :)
                               have q857 := fun (q6 : (¬(2 * ParamV.P u / q3)⁻¹ + (ParamV.P u ^ 100)⁻¹ ≤ ParamV.f u :)) => have q369 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q368 q6 :);
                                 have q370 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q369 :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q346 q347 q370 q470 :);
                                 have q472 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q310 _ q322 _ q312 q185 q471 :); have q473 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q296 q309 q472 :);
                                 have q495 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q473 q494 :); have q496 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q292 q495 :);
                                 have q849 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q848 (log_inv (ParamV.P u)) q70 q83 (log_inv
                                 (ParamV.P u ^ 100 :)) q110 q154 q186 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q274 q282 q235 q472 :); have q850 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
                                 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q677 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q849 :); have q851 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q663 q675 q850 :);
                                 have q852 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q656 q851 :); have q853 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q588 q852 :);
                                 have q854 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q496 q853 :); have q855 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q286 q854 :);
                                 have q856 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q191 q855 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q856 :)
                               exact Eq.mpr q5 (Classical.byContradiction q857))) (fun _ => id)
  have ok : Often K (1 - 1/u.X) f :=
    hf.imp (sub_le_sub le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := ParamV.P u ^ 100
                                   let q3 : ℝ := Nat.cast (Param.r u.base)
                                   let q4 : ℝ := Nat.cast u.base.t
                                   let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 9999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q4))
                                   let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (q3 ^ 100)) + q5
                                   let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2⁻¹) + q6
                                   let q8 := log q3
                                   have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 1 q8
                                   let q10 := log (ParamV.P u)
                                   have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q10) _ q9
                                   let q12 := log q3⁻¹
                                   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9999 (log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q4) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q12) _ q11
                                   have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q13
                                   have q15 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q14
                                   have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q4)) _
                                     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
                                   have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10001 q8) _ q16
                                   have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q17
                                   have q19 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_inv q3)
                                   have q20 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q18 q19
                                   have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q10
                                   have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10001 q8) _ q21
                                   let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 9999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q4) + OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
                                   have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q22
                                   have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q24
                                   let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10001 q8 + q23
                                   have q27 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q26 + q7) (OAI.NumberTheory.HeckeWeil.Money.scale 100 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10001 q8 + q23 + q7) q10 q25
                                   have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log q2)
                                   have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2⁻¹)) _ q28
                                   have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q29
                                   have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q30
                                   have q32 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
                                   have q33 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q31 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32)
                                   have q34 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q20 q33
                                   have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log q2⁻¹)
                                   have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log q2)) _ q35
                                   have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q36
                                   have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q37
                                   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q2⁻¹)) _ q28
                                   have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q39
                                   have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q40
                                   have q42 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q41
                                   have q43 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv q2)
                                   have q44 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q38 q42 q43
                                   let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q2⁻¹)
                                   let q46 := q45 + q6
                                   have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 10000 q8
                                   have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q47
                                   have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q48
                                   have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q49
                                   let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q8
                                   let q52 := q51 + q23
                                   have q53 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 100 (q52 + q46) (q26 + q46) q8 q50
                                   have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q6 _ q45 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q5 _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
                                   have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100
                                   have q56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q55)
                                   have q57 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q44 q56
                                   have q58 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q34 q57
                                   let q59 := q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q3 ^ 100)) + q5)
                                   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9999 _ q23 q51 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9999 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9999 _)))
                                   let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q4)
                                   have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 9999 9999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q4) :)
                                   have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q3 ^ 100)) :) _ q62
                                   have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q63
                                   have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q51 + (q61 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q12)) _ q64
                                   have q66 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ q4 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)
                                     (@OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                   have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q60 q65 q66
                                   have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 9999 q8
                                   have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q68
                                   have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q61 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q12) _ q69
                                   have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q70
                                   have q72 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                   have q73 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q4 q72
                                   have q74 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                   have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q74 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)))
                                   have q76 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q75
                                   have q77 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q76 (Param.r_eq u.base)
                                   have q78 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q73 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77)
                                   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q71 q78
                                   have q80 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q67 q79
                                   have q81 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q73 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q77)
                                   have q82 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q81
                                   have q83 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
                                   have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                   have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                   have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q84 q85
                                   have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
                                   have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q86 q87
                                   have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q83 q88
                                   have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q89
                                   have q91 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.X u)
                                   have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (q3⁻¹)
                                   have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (1 * q3⁻¹) _ q91 q92
                                   have q94 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q90 q93
                                   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q8) _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q61 q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12))
                                   have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q98
                                   let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q8 + (q61 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q12)
                                   have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2)) _ q35
                                   have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q3 ^ 100)) + q5 :) _ q101
                                   have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q102
                                   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (log (q3 ^ 100) :)
                                   have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q105
                                   have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log q2⁻¹)) _ q106
                                   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q107
                                   have q109 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q81
                                   have q110 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                   have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q110 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q85) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
                                   have q112 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q111 q84
                                   have q113 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q112 (@And.left _ _ (@ParamV.P_bounds u))
                                   have q114 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q109 q113
                                   have q115 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q100 _ q7 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q10
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q10 q21))) q114
                                   have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9999 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q4)
                                   have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q12) _ q116
                                   have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q8) _ q117
                                   have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q118
                                   have q129 := fun (q120 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                     (q121 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                     have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q120 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q121 :); have q127 := (fun (q122 : log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q122) :);
                                     have q126 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q123 q125 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q126 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q127 :)
                                   have q130 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q129 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                   have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                   have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                   have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                   have q134 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                   have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q134 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) q85) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                   have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q132 q135
                                   have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                   have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q131 q137
                                   have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q138
                                   have q140 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q139 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
                                   have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q140 (Param.t_big u.base)
                                   have q142 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q141
                                   have q143 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q130 q142
                                   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 9999 _) q119 q143
                                   have q145 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q115 q144
                                   have q149 := fun (q1 : (¬(ParamV.P u ^ 100)⁻¹ ≤ 1 / ParamV.X u :)) => have q95 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q94 q1 :);
                                     have q96 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q95 :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q82 q96 :);
                                     have q104 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q99 q103 q97 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q104 q145 :);
                                     have q147 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q80 q146 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q58 q147 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q148 :)
                                   exact Classical.byContradiction q149))) (fun _ => id)
  obtain ⟨s, hs, hs'⟩ := ev
  refine ⟨s, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, mul_comm]
    exact (inv_mul_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q3 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                have q4 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) q3
                                let q5 : ℝ := Nat.cast (Param.r u.base)
                                have q6 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
                                have q8 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q7
                                have q9 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q8 (Param.r_eq u.base)
                                have q10 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q4 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q9)
                                have q11 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q10
                                have q12 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q12 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 99))
                                have q14 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q13 q14
                                have q16 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q15 (@And.left _ _ (@ParamV.P_bounds u))
                                have q17 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q11 q16
                                let q19 := q5 ^ 60
                                let q20 := q19⁻¹ * ParamV.P u
                                have q27 := fun (q18 : q20 ≤ 0) (q21 : 0 < q19⁻¹) => have q25 := (fun (q22 : 0 < ParamV.P u) => have q23 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q21 q22 :);
                                  (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q23 q18 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q25 :)
                                have q33 := fun (q28 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q20 ≤ 0) => have q31 := (fun (q29 : 0 < q20) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _
                                  (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q20 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q20) q29) q28 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q31 :)
                                have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (2 * ParamV.P u) (ParamV.X u ^ 60 :)
                                have q35 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q35 q14
                                have q37 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 60
                                have q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ q37 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 59))
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 59))
                                have q39 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q38
                                have q40 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q36 q39
                                have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ _)
                                  (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)))
                                have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q34 q41
                                have q43 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q42
                                have q47 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 60 q10
                                have q48 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q19) q47
                                have q51 := fun (q1 : (¬0 < 2 * ParamV.P u / ParamV.X u ^ 60 :)) => have q44 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q43 q1 :); have q45 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q44 :);
                                  have q46 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q33 q45 :); have q49 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q27 q46 q48 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q17 q49 :)
                                exact Classical.byContradiction q51))).mp hs
  · intro w hw
    obtain ⟨e, rfl⟩ := padRes_surjective _ _ w
    obtain ⟨s', hs, hh⟩ := Spec.branches ok e
    exact ⟨s', hs, fun σ hσ => Spec.vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩

end SAV.Bridge
