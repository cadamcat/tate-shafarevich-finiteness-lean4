-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Harvest
public import OAI.NumberTheory.ShaAV.Seed.SecCRT

/-!
# Global tuple of sections for a request

Apply the rounding lemma at the marked prime and the auxiliary prime at
which we will force the majority orbit. Establish the bounds needed to
apply the arithmetic CI estimate.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Module

variable [NNData] {X : AV} [X.Standard] {K : Amb} [NumberField K]
variable {u : ParamV} {R : ℝ} {p q : Nat.Primes}

omit [NNData] in
private lemma round_bound
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R) :
    u.X * R * ell u + log (finrank ℂ (X.sec 1 (ell u))) + adelicCost K +
      (2 * log p.val + 2 * log q.val) ≤ limit u R := by
  have hdim : log (finrank ℂ (X.sec 1 (ell u))) ≤ ell u :=
    (X.log_finrank_sec_le ..).trans (by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 : ℝ := Nat.cast (Fintype.card X.ι)
                                         let qq3 : ℝ := Nat.cast (ell u)
                                         let qq4 := qq3 + 1
                                         let qq5 := log qq4
                                         let qq6 := log qq5
                                         let qq7 := qq5 * qq2
                                         let qq8 := log qq7
                                         let qq9 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq8
                                         let qq10 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq6 + qq9
                                         let qq11 := OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1) + qq10
                                         let qq12 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq5
                                         let qq13 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 1 + qq12
                                         let qq14 := log (ParamV.P u)
                                         have qq15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 176912802562195907154608458403776293135454500 qq14
                                         have qq16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq15
                                         have qq17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq13 _ qq16
                                         have qq18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq17
                                         let qq19 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq2)
                                         let qq20 := ParamV.P u ^ 300
                                         let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310451515 (log qq20)
                                         let qq22 : ℝ := Nat.cast u.base.t
                                         let qq23 := qq22 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                         let qq24 := log qq23
                                         let qq25 := log qq22
                                         let qq26 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq25
                                         let qq27 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222510433333695938946731025980666675200000000000 qq24 + qq26
                                         let qq28 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 (log qq14)
                                         let qq29 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 (log (rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq28
                                         let qq30 : ℝ := Nat.cast (Param.r u.base)
                                         let qq31 := log qq30
                                         let qq32 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 (log qq31)
                                         let qq33 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq22
                                         let qq34 := log qq33
                                         let qq35 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq34
                                         let qq36 := qq32 + (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq35)
                                         let qq37 := qq29 + qq36
                                         let qq38 := qq19 + qq21 + qq27 + qq37
                                         have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq38 _ qq18
                                         let qq40 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq14
                                         let qq41 := qq13 + qq40 + qq11
                                         let qq42 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135454500 qq14
                                         let qq43 := qq13 + qq42 + qq11
                                         have qq44 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310451515 300 (qq41 + qq38) (qq43 + qq38) qq14 qq39
                                         have qq45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 _ _ qq27 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 qq21 _ qq19 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 _)))
                                         have qq46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq41 _ qq45
                                         have qq47 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                                         have qq48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq44 qq46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq47)
                                         have qq49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq13 qq40 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq12 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738741934446207323316571495504939060977205248 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                         let qq50 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620903030 (log qq20)
                                         let qq51 := qq19 + qq50
                                         let qq52 := qq51 + qq27
                                         let qq53 := qq52 + qq37
                                         have qq54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq53 _ qq49
                                         let qq55 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738741934446207323316571495504939060977205248 1 + qq12
                                         let qq56 := qq55 + qq40
                                         let qq57 := qq56 + qq11
                                         let qq58 := qq57 + qq53
                                         have qq59 := OAI.NumberTheory.HeckeWeil.Money.payScale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq58
                                           (qq41 + qq53) 1 qq54
                                         have qq60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq40 _ qq55 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 _)))
                                         have qq61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq53 _ qq60
                                         have qq62 := OAI.NumberTheory.HeckeWeil.Money.payScale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 1 qq58
                                           (qq55 + (OAI.NumberTheory.HeckeWeil.Money.scale 12040061438896138000142911021203368658547630445019687248708129920747687904943991891379093504
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq14) + qq11 + qq53)
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq61
                                         have qq63 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq59 qq62 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                         have qq64 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq48 qq63
                                         have qq65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq52 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq29 _ qq36 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 _ _ qq28 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 _)))
                                         have qq66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq57 _ qq65
                                         have qq67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq61 qq66 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                         have qq68 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523 60200307194480690000714555106016843292738152225104333336959389467310259806666752000
                                           (log 1)
                                         have qq69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq68
                                         have qq70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq10 _ qq69
                                         have qq71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq70
                                         let qq72 := OAI.NumberTheory.HeckeWeil.Money.scale 12040061438896138000142911021203368658547630445019687248708129920747687904943991891379093504 (log (rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq28
                                         let qq73 := qq72 + qq36
                                         let qq74 := qq52 + qq73
                                         have qq75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq74 _ qq71
                                         have qq76 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                         have qq77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 _) qq75 qq76
                                         have qq78 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq67 qq77
                                         have qq79 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq64 qq78
                                         have qq80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq73 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6020030719448069000071455510601684329273815222510433333695938946731025980666675200000000000 _ qq27 qq51 qq24
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6020030719448069000071455510601684329273815222510433333695938946731025980666675200000000000 _ _ qq26 qq24
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6020030719448069000071455510601684329273815222510433333695938946731025980666675200000000000 qq24)))
                                         let qq81 := qq56 + (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1) + qq10)
                                         have qq82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq81 _ qq80
                                         let qq83 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq24
                                         let qq84 := qq83 + qq26
                                         let qq85 := qq81 + (qq51 + qq84 + qq73)
                                         have qq86 := OAI.NumberTheory.HeckeWeil.Money.payScale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 100000000 qq85 (qq81 + qq74) qq24 qq82
                                         have qq87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq73 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq84 _ qq51 qq25
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq26 _ qq83 qq25
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq25)))
                                         have qq88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq81 _ qq87
                                         let qq89 := qq51 + (qq83 + OAI.NumberTheory.HeckeWeil.Money.scale 120400614388961380001429110212033686585476304450208666673918778934620519613333504000 qq25) + qq73
                                         have qq90 := OAI.NumberTheory.HeckeWeil.Money.payScale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 1 qq85 (qq81 + qq89) qq25 qq88
                                         have qq91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq22
                                         have qq92 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq91
                                         have qq93 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 qq92
                                         have qq94 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq93
                                         have qq95 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq86 qq90 qq94
                                         have qq96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq8
                                         have qq97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq6) _ qq96
                                         have qq98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1)) _ qq97
                                         have qq99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq98
                                         have qq100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq89 _ qq99
                                         have qq101 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq6
                                         have qq102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq8) _ qq101
                                         have qq103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1)) _ qq102
                                         have qq104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq103
                                         have qq105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq89 _ qq104
                                         have qq106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (qq83 + OAI.NumberTheory.HeckeWeil.Money.scale 120400614388961380001429110212033686585476304450208666673918778934620519613333504000 qq25) _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq19 _ qq50 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _))
                                         have qq107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq73 _ qq106
                                         let qq108 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq6
                                         let qq109 := qq108 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq8
                                         let qq110 := qq56 + (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1) + qq109)
                                         have qq111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq110 _ qq107
                                         have qq112 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq105 qq111
                                         have qq113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
                                         have qq114 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq113
                                         have qq115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq2
                                         have qq116 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast 1) 2
                                         have qq117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                         have qq118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                         have qq119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ 1 _ _ qq117 qq118
                                         have qq120 := one_rpow (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                         have qq121 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq119 qq120
                                         have qq122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq116 qq121
                                         have qq123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq122 qq113
                                         have qq124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' qq3
                                         have qq125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq123 qq124
                                         have qq126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq125 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
                                         have qq127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co log _ _ qq126
                                         have qq128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq115 qq127
                                         have qq129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq2 qq5
                                         have qq130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq128 qq129
                                         have qq131 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq130 qq113
                                         have qq139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992682206282006862276479787960716444205882829920946364150828430111398798699720140126523 60200307194480690000714555106016843292738152225104333336959389467310259806666752000
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq35 _ qq139
                                         have qq141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq32 _ qq140
                                         have qq142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq72 _ qq141
                                         let qq143 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log qq2)
                                         let qq144 := qq143 + qq50
                                         let qq145 := qq144 + qq84
                                         have qq146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq142
                                         have qq147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq110 _ qq146
                                         have qq148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq73 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq84 _ qq144 qq25
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq26 _ qq83 qq25
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq25)))
                                         have qq149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq110 _ qq148
                                         have qq150 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq147 qq149
                                         have qq151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq34
                                         have qq152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992682206282006862276479787960716444205882829920946364150828430111398798699720140126523
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq151
                                         have qq153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq32 _ qq152
                                         have qq154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq72 _ qq153
                                         have qq155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq154
                                         have qq156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq110 _ qq155
                                         have qq166 := fun (qq157 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (qq158 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                           have qq160 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq157 :); have qq161 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) qq158 :);
                                           have qq164 := (fun (qq159 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq162 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq161
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq159) :); have qq163 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq160 qq162 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq163 :) :);
                                           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq164 :)
                                         have qq167 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq166 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                         have qq168 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                         have qq169 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have qq170 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                         have qq171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq170 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                         have qq172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq117 qq171
                                         have qq173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq172 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                         have qq174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq168 qq173
                                         have qq175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq174
                                         have qq176 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq175 qq91
                                         have qq177 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq176 (Param.t_big u.base)
                                         have qq178 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq177
                                         have qq179 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq167 qq178
                                         have qq180 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq179
                                         have qq181 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq180
                                         have qq182 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq150 qq156 qq181
                                         have qq183 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 361201843166884140004287330636101059756428913350626000021756336803861558840000512000 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000086844066927987146567678238756515930889698127429957021528154315486879600491888640000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1)) _ qq183
                                         have qq185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq109 _ qq184
                                         have qq186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq56 _ qq185
                                         let qq187 := OAI.NumberTheory.HeckeWeil.Money.scale 120400614388961380001429110212033686585476304450208666673918778934620519613333504000 qq34
                                         let qq188 := qq145 + (qq72 + (qq32 + (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992682206282006862276479787960716444205882829920946364150828430111398798699720140126523
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq187)))
                                         have qq189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq188 _ qq186
                                         let qq190 := OAI.NumberTheory.HeckeWeil.Money.scale 361201843166884140004287330636101059756428913350626000021756336803861558840000512000 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523
                                           (log 1) + qq109
                                         let qq191 := qq56 + qq190 + qq188
                                         have qq192 := OAI.NumberTheory.HeckeWeil.Money.payScale 8684406692798714656767823875651593088969727672403121212282263358877443670617420579471360000000000000000000008684406692798714656767823875651593088969812742995702152815431548687960049188864 10000 qq191
                                           (qq110 + qq188) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq189
                                         have qq193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq190 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 qq55 _ qq40 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 _ _ qq12 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738741934446207323316571495504939060977205248 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 _)))
                                         have qq194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq188 _ qq193
                                         let qq195 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000120400614388961380001429110212033686585477483868892414646633142991009878121954410496 1 + qq12 + qq40
                                         let qq196 := qq195 + qq190
                                         have qq197 := OAI.NumberTheory.HeckeWeil.Money.payScale 8684406692798714656767823875651593088969727672403121212282263358877443670617420579471360000000000000000000008684406692798714656767823875651593088969812742995702152815431548687960049188864 6932 qq191
                                           (qq196 + qq188) 1 qq194
                                         have qq198 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq192 qq197 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                         have qq199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992682206282006862276479787960716444205882829920946364150828430111398798699720140126523
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq187 _ qq199
                                         have qq201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq32 _ qq200
                                         have qq202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq72 _ qq201
                                         have qq203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq202
                                         have qq204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq196 _ qq203
                                         have qq205 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992802606896395823656481217070928477892468306225396572817502348890333419219333473630523 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992682206282006862276479787960716444205882829920946364150828430111398798699720140126523
                                           (log 1)
                                         have qq206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 361201843166884140004287330636101059756428913350626000021756336803861558840000512000 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq205
                                         have qq207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq109 _ qq206
                                         have qq208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq207
                                         have qq209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq145 + (qq72 + (qq32 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq187)))) _ qq208
                                         have qq210 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq220 := fun (qq211 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (qq212 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                           have qq214 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq211 :); have qq215 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) qq212 :);
                                           have qq218 := (fun (qq213 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have qq216 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq215
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) qq213) :);
                                           have qq217 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq214 qq216 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq217 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq218 :)
                                         have qq221 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq220 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                         have qq222 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq210 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) qq167 qq221
                                         have qq223 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq204 qq209 qq222
                                         have qq224 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq198 qq223
                                         have qq225 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq182 qq224
                                         have qq228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq151
                                         have qq229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq32 _ qq228
                                         have qq230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq72 _ qq229
                                         have qq231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq230
                                         let qq232 := qq195 + (OAI.NumberTheory.HeckeWeil.Money.scale 361201843166884140004287330636101059756428913350626000021756336803861558840000512000 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + qq109)
                                         have qq233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq232 _ qq231
                                         have qq234 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000
                                           (log qq31)
                                         have qq235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq35) _ qq234
                                         have qq236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq72 _ qq235
                                         have qq237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq236
                                         have qq238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq232 _ qq237
                                         have qq239 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq33
                                         have qq240 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq31
                                         let qq242 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq22)
                                         have qq246 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq33
                                         have qq247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq242) _ qq246
                                         have qq248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq31) _ qq247
                                         have qq249 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq242
                                         have qq250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq249
                                         have qq251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq31) _ qq250
                                         have qq257 := fun (qq241 : qq242 = qq33) (qq243 : qq242 ≤ qq31) => have qq245 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq241 :);
                                           have qq252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq248 qq251 qq245 :); have qq255 := (fun (qq244 : qq31 < qq33) => have qq253 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq242 qq31 qq251 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq31)) qq243)
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq31 qq33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq31)) qq248 qq244) :);
                                           have qq254 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq252 qq253 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq254 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq255 :)
                                         have qq258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq22 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                         have qq260 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq258 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq259)
                                         have qq261 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq22 qq259
                                         have qq262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq30
                                         have qq263 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                         have qq264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq263 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq22 qq22 qq118 qq91))
                                         have qq265 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq262 qq264
                                         have qq266 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq265 (Param.r_eq u.base)
                                         have qq267 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq266
                                         have qq268 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq261 qq267
                                         have qq269 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq257 qq260 qq268
                                         have qq270 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq239 _ _ _ qq240 qq179 qq269
                                         have qq271 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq233 qq238 qq270
                                         have qq272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 361201843166884140004287330636101059756428913350626000021756336803861558840000512000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1)) _ qq272
                                         have qq274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq109 _ qq273
                                         have qq275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq274
                                         let qq276 := qq32 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq35)
                                         let qq277 := qq145 + (qq72 + qq276)
                                         have qq278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq277 _ qq275
                                         let qq279 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + qq109
                                         let qq280 := qq195 + qq279
                                         have qq281 := OAI.NumberTheory.HeckeWeil.Money.payScale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 6 (qq280 + qq277) (qq232 + qq277) (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq278
                                         have qq282 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq281 qq238
                                         have qq283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq72 _ qq276 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq28 _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 _)))
                                         have qq284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq280 _ qq283
                                         have qq285 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq14
                                         let qq287 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq31
                                         have qq289 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq31
                                         have qq294 := fun (qq286 : 0 < qq287) => have qq292 := (fun (qq288 : qq31 ≤ 0) => have qq290 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq289 qq288 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq290 qq286 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq292 :)
                                         let qq296 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq287
                                         let qq297 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq31
                                         let qq302 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq31
                                         let qq303 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq33 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq242
                                         let qq304 := qq302 + qq296 + qq303
                                         have qq305 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq304 (qq297 + qq296 + qq303) qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq31
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ qq297 qq296 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq31)))
                                         have qq306 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq304 (qq302 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq287 + qq303) qq287 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq303 qq287
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq296 _ qq302 qq287 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq287)))
                                         have qq310 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq33
                                         have qq311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 qq242) _ qq310
                                         have qq312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq302 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq287) _ qq311
                                         have qq313 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq242
                                         have qq314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq313
                                         have qq315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq302 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq287) _ qq314
                                         have qq325 := fun (qq295 : qq296 = qq297) (qq298 : qq242 = qq33) (qq299 : qq242 ≤ qq31) (qq300 : 0 < qq33) => have qq307 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq295 :);
                                           have qq308 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq305 qq306 qq307 :); have qq309 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq298 :);
                                           have qq316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq312 qq315 qq309 :); have qq317 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq308 qq316 :);
                                           have qq318 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq315 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq302 qq297 _ qq31
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq31))) qq299 :); have qq323 := (fun (qq301 : qq287 ≤ 0) => have qq319 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq303 qq287 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq296 _ qq297 qq287 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq287)))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) qq301 :); have qq320 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq33
                                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq303 _ qq33 qq311) qq300) qq319 :);
                                           have qq321 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq318 qq320 :); have qq322 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq317 qq321 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.crash _ qq322 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq323 :)
                                         have qq326 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq31
                                         have qq327 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq325 qq326 qq260 qq268 qq179
                                         have qq328 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq294 qq327
                                         let qq330 := log (qq30 ^ 100)
                                         let qq336 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq14
                                         let qq337 := qq336 + qq302
                                         let qq338 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq330
                                         let qq339 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq242)
                                         let qq340 := qq336 + qq297
                                         let qq341 := qq340 + qq339
                                         have qq342 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq337 + qq339) qq341 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq31
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq302 qq297 _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq31)))
                                         have qq343 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq330
                                         have qq344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq242) _ qq343
                                         have qq345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq33) _ qq344
                                         have qq346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq337 _ qq345
                                         have qq349 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 qq242
                                         have qq350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq330) _ qq349
                                         have qq351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq350
                                         have qq352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq337 _ qq351
                                         let qq358 := qq336 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq31
                                         have qq359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq344
                                         have qq360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq358 _ qq359
                                         have qq361 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq14
                                         have qq362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq31) _ qq361
                                         have qq363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq242)) _ qq362
                                         have qq365 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq31 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq242)))
                                         have qq366 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq33
                                         have qq367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq242) _ qq366
                                         have qq368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq31) _ qq367
                                         have qq370 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 qq31
                                         have qq371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq336 _ qq370
                                         have qq372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq339 _ qq371
                                         have qq373 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (qq358 + qq339) qq341 qq31 qq372
                                         have qq380 := fun (qq329 : qq330 = qq297) (qq331 : qq242 = qq33) (qq332 : qq242 ≤ qq31) (qq333 : qq330 ≤ qq14) (qq334 : 0 < qq33) =>
                                           have qq347 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq329 :); have qq348 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq342 qq346 qq347 :);
                                           have qq353 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq331 :); have qq354 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ qq337 qq33
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ qq33 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq33))) qq352 qq353 :);
                                           have qq355 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq352 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq337 _ _ qq31
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq302 _ qq336 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq31))) qq332 :);
                                           have qq356 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq354 qq355 :); have qq357 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq348 qq356 :);
                                           have qq364 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq360 qq363 qq333 :); have qq369 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq365 qq368 qq334 :); have qq378 := (fun
                                           (qq335 : qq14 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 qq31) => have qq374 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq358 _ qq339 qq14 qq362) qq373 qq335 :); have qq375 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq369 qq374 :);
                                           have qq376 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq364 qq375 :); have qq377 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq357 qq376 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.crash _ qq377 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq378 :)
                                         have qq381 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq30 100
                                         have qq382 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq261 qq267
                                         have qq383 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 qq382
                                         have qq384 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                         have qq385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq30 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq384 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq30 qq30 _ _ qq262 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq30 99))
                                         have qq386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                         have qq387 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq385 qq386
                                         have qq388 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq387 (@And.left _ _ (@ParamV.P_bounds u))
                                         have qq389 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq383 qq388
                                         have qq390 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq380 qq381 qq260 qq268 qq389 qq179
                                         have qq391 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 qq31) _
                                           (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq31 _ qq240 6) _ _ _ qq285 qq328 qq390
                                         have qq392 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq282 qq284 qq391
                                         have qq393 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq271 qq392
                                         have qq394 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752
                                           (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                         have qq395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 120400614388961380001429110212033686585476304450208666673918778934620519613333504000
                                           (log qq14)) _ qq394
                                         have qq396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq276 _ qq395
                                         have qq397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq145 _ qq396
                                         have qq398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq280 _ qq397
                                         let qq399 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 (log (rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 120400614388961380001429110212033686585476304450208666673918778934620519613333504000
                                           (log qq14) + qq276
                                         have qq400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq399 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq84 _ qq144 qq24
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq83 _ qq26 qq24
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq24)))
                                         have qq401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq280 _ qq400
                                         have qq402 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq23
                                         let qq404 : ℝ := Nat.cast u.Y
                                         have qq407 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq404
                                         have qq408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq23 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ qq407
                                         have qq409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq23
                                         have qq410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ qq409
                                         have qq411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq404) _ qq410
                                         have qq419 := fun (qq403 : qq404 ≤ qq23) (qq405 : rexp
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ qq404) =>
                                           have qq412 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq408 qq411 qq403 :); have qq414 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq408 qq405 :); have qq417 := (fun
                                           (qq406 : qq23 < rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                           have qq413 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq411 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq406 :); have qq415 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq413 qq414 :);
                                           have qq416 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq412 qq415 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq416 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq417 :)
                                         have qq420 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq404
                                         have qq421 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                         have qq422 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 8) (Nat.cast 1 * (10 ^ 8)⁻¹) :))
                                         have qq423 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                         have qq424 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                         have qq425 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                         have qq426 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq424 qq425
                                         have qq427 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                         have qq428 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                         have qq429 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq427 qq428
                                         have qq430 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq426 qq429
                                         have qq431 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq423 qq430
                                         have qq432 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq431
                                         have qq433 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                         have qq434 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq432 qq433
                                         have qq435 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq117 qq434
                                         have qq436 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                         have qq437 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq435 qq436
                                         have qq438 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq422 qq437
                                         have qq439 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq421 qq438
                                         have qq440 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq91 qq439
                                         have qq441 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq420 qq440
                                         have qq442 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq441 (ParamV.y_small u)
                                         have qq443 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq419 qq442 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ qq404 _ qq404 qq175 qq420) (@ParamV.y_big u))
                                         have qq444 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ qq402 (@exp_pos _) qq443
                                         have qq445 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq398 qq401 qq444
                                         have qq446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 qq5
                                         have qq447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000120400614388961380001429110212033686585477483868892414646633142991009878121954410496 1) _ qq446
                                         have qq448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq40 _ qq447
                                         have qq449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq279 _ qq448
                                         let qq450 := OAI.NumberTheory.HeckeWeil.Money.scale 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 qq24 + qq26
                                         let qq451 := qq144 + qq450 + qq399
                                         have qq452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq451 _ qq449
                                         let qq453 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq5
                                         let qq454 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000120400614388961380001429110212033686585477483868892414646633142991009878121954410496 1 + qq453 + qq40
                                         have qq455 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1)) _ qq455
                                         have qq457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq109 _ qq456
                                         have qq458 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq454 _ qq457
                                         have qq459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq451 _ qq458
                                         have qq460 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 1 (qq454 + qq279 + qq451) (qq454 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + qq109) + qq451) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq459
                                         have qq461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ qq108 qq8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 qq8))
                                         have qq462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq454 _ qq461
                                         have qq463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq451 _ qq462
                                         have qq464 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq460 qq463
                                         have qq465 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq4
                                         have qq466 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ qq114 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                         let qq471 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq7
                                         have qq472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 qq3)
                                         have qq473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + qq471) _ qq472
                                         have qq474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 qq3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
                                         have qq475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + qq471) _ qq474
                                         have qq476 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq473 qq475
                                         have qq479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 qq3)
                                         have qq480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + qq471) _ qq479
                                         have qq481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 qq7)
                                         have qq482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq3) _ qq481
                                         have qq485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
                                         have qq486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + OAI.NumberTheory.HeckeWeil.Money.scale 4 qq7) _ qq485
                                         have qq487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq3)
                                         have qq488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + OAI.NumberTheory.HeckeWeil.Money.scale 4 qq7) _ qq487
                                         let qq490 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq3
                                         have qq491 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (qq490 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + qq471))
                                           (qq490 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq4 + OAI.NumberTheory.HeckeWeil.Money.scale 4 qq7)) qq7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ qq7 qq481)
                                         have qq492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq490 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq471 qq4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq4))
                                         have qq498 := fun (qq467 : qq4 = qq4) (qq468 : qq3 < qq7) (qq469 : 1 ≤ qq3) => have qq477 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq467 :);
                                           have qq478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq471 qq4
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq4))) qq476 qq477 :); have qq483 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq480 qq482 qq468 :);
                                           have qq484 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq478 qq483 :); have qq489 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq486 qq488 qq469 :); have qq496 := (fun
                                           (qq470 : qq471 ≤ qq4) => have qq493 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq491 qq492 qq470 :); have qq494 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq489 qq493 :);
                                           have qq495 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq484 qq494 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq495 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq496 :)
                                         have qq499 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq4
                                         have qq500 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ qq113
                                         have qq501 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq383 qq388
                                         have qq502 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 qq501
                                         have qq503 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                         have qq504 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                         have qq505 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq386 qq504
                                         have qq506 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                         have qq507 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq505 qq506
                                         have qq508 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq503 qq507
                                         have qq509 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ qq113 qq508
                                         have qq510 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq509 (ell_eq u)
                                         have qq511 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq510
                                         have qq512 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq502 qq511
                                         have qq513 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ qq500 qq512
                                         have qq519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq399 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310451515 _ qq144 qq450 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 qq21 qq50 qq143 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310451515 589709341873986357182028194679254310451515 _)))
                                         have qq520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq454 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + (qq108 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq8))) _ qq519
                                         have qq521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310451515 _ qq9 qq108 qq8
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 589709341873986357182028194679254310451515 qq8))
                                         have qq522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq454 _ qq521
                                         let qq523 := qq143 + qq21 + qq450
                                         let qq524 := qq523 + qq399
                                         have qq525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq524 _ qq522
                                         have qq526 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq20
                                         have qq527 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq7
                                         have qq532 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq20
                                         have qq533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq7) _ qq532
                                         have qq534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq3) _ qq533
                                         have qq535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq7 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq20) _
                                           (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq3)
                                         have qq543 := fun (qq528 : qq3 = qq20) (qq529 : qq3 < qq7) => have qq531 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq528 :);
                                           have qq536 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq534 qq535 qq531 :); have qq537 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq535
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ qq471 _ qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq7))) qq529 :); have qq541 := (fun
                                           (qq530 : qq7 ≤ qq20) => have qq538 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq7
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ qq471 _ qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq7))) qq534 qq530 :);
                                           have qq539 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq537 qq538 :); have qq540 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq536 qq539 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.crash _ qq540 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq541 :)
                                         have qq547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq523 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq29 _ qq276 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq28 _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 _)))
                                         let qq548 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292739331643788081309673753523699618315287658496 1 + qq453
                                         let qq549 := qq108 + qq9
                                         let qq550 := OAI.NumberTheory.HeckeWeil.Money.scale 7705639320893528320091463053570155941470483484813354667130801851815713255253344257733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + qq549
                                         let qq551 := qq548 + qq40 + qq550
                                         have qq552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq551 _ qq547
                                         have qq553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq550 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 qq548 _ qq40 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 _ _ qq453 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292739331643788081309673753523699618315287658496 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 _)))
                                         have qq554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq524 _ qq553
                                         have qq555 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq552 qq554
                                         have qq556 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 7705639320893528320091463053570155941470483484813354667130801851815713255253344256000 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq557 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1)) _ qq556
                                         have qq558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq549 _ qq557
                                         have qq559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq454 _ qq558
                                         have qq560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq524 _ qq559
                                         let qq561 := qq454 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 173688133855974293135356477513031861779394553448062424245645267177548873412348411589427199999999999999999985484813178402685932961005031644922098351136146342936968330779001732217919053613757046
                                           (log 1) + qq549) + qq524
                                         have qq562 := OAI.NumberTheory.HeckeWeil.Money.payScale 60200307194480690000714555106016843292738152225104333336959389467310259806666752000 128 qq561 (qq454 + qq550 + qq524) (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq560
                                         have qq563 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq562
                                         have qq564 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq555 qq563
                                         let qq565 := qq523 + (qq29 + qq276)
                                         have qq566 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135454500 340282366920938463463374607431768211456 (qq551 + qq565) qq561
                                           (log qq14 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq564
                                         let qq573 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq242)
                                         let qq574 := qq340 + qq573
                                         have qq575 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq337 + qq573) qq574 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq337 qq340 _ qq31
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq302 qq297 qq336 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq31)))
                                         have qq578 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 qq242
                                         have qq579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq330) _ qq578
                                         have qq580 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq579
                                         have qq581 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq337 _ qq580
                                         let qq587 := qq336 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq31
                                         have qq588 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq242) _ qq343
                                         have qq589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33) _ qq588
                                         have qq590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq587 _ qq589
                                         have qq591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq31) _ qq361
                                         have qq592 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq242)) _ qq591
                                         have qq594 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq31 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq33 + (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq242)))
                                         have qq595 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq33
                                         have qq596 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq338 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq242) _ qq595
                                         have qq597 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq14 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq31) _ qq596
                                         have qq599 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 qq31
                                         have qq600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq336 _ qq599
                                         have qq601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq573 _ qq600
                                         have qq602 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (qq587 + qq573) qq574 qq31 qq601
                                         have qq609 := fun (qq567 : qq330 = qq297) (qq568 : qq242 = qq33) (qq569 : qq242 ≤ qq31) (qq570 : qq330 ≤ qq14) (qq571 : 0 < qq33) =>
                                           have qq576 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq567 :); have qq577 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq575
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq573 _ qq337 qq330 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq330
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq338 _ _ qq330 qq343))) qq576 :); have qq582 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq568 :);
                                           have qq583 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ qq337 qq33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ qq33
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq33))) qq581 qq582 :); have qq584 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq581
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq337 _ _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 qq302 _ qq336 qq31 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq31))) qq569 :);
                                           have qq585 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq583 qq584 :); have qq586 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq577 qq585 :);
                                           have qq593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq590 qq592 qq570 :); have qq598 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq594 qq597 qq571 :); have qq607 := (fun
                                           (qq572 : qq14 < OAI.NumberTheory.HeckeWeil.Money.scale 32 qq31) => have qq603 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq587 _ qq573 qq14 qq591) qq602 qq572 :); have qq604 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq598 qq603 :);
                                           have qq605 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq593 qq604 :); have qq606 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq586 qq605 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.crash _ qq606 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq607 :)
                                         have qq610 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq609 qq381 qq260 qq268 qq389 qq179
                                         have qq611 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 qq31) _
                                           (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq31 _ qq240 5) _ _ _ qq285 qq328 qq610
                                         have qq612 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq285 128 qq611
                                         have qq613 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq566 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135454500 qq551 _ qq565 qq14
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135454500 _ _ qq550 qq14
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 176912802562195907154608458403776293135454500 qq40 qq42 qq548 qq14 qq16))) qq612
                                         let qq615 := qq548 + qq42
                                         have qq616 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1)
                                         have qq617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7705639320893528320091463053570155941470483484813354667130801851815713255253344257733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq616
                                         have qq618 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq549 _ qq617
                                         have qq619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq615 _ qq618
                                         have qq620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq565 _ qq619
                                         have qq621 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7705639320893528320091463053570155941470483484813354667130801851815713255253344257733 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq622 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1)) _ qq621
                                         have qq623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq549 _ qq622
                                         have qq624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq615 _ qq623
                                         have qq625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq565 _ qq624
                                         let qq626 := qq615 + (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646051557984823151296191352681822214780151136256
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1) + qq549)
                                         have qq627 := OAI.NumberTheory.HeckeWeil.Money.payScale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523 1
                                           (qq615 + (OAI.NumberTheory.HeckeWeil.Money.scale 7705639320893528320091463053570155941470483484813354667130801851815713255253344257733 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1) + qq549) + qq565) (qq626 + qq565) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq625
                                         have qq628 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                         have qq629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq35 _ qq628
                                         have qq630 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq32 _ qq629
                                         have qq631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq29 _ qq630
                                         have qq632 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq523 _ qq631
                                         have qq633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq626 _ qq632
                                         have qq634 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq627 qq633
                                         have qq635 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq210 1
                                         have qq641 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                         have qq642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq641
                                         have qq648 := fun (qq636 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                           (qq637 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                           have qq639 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq636 :); have qq640 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) qq637 :);
                                           have qq646 := (fun (qq638 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                           have qq643 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) qq642 qq638 :); have qq644 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq640 qq643 :);
                                           have qq645 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq639 qq644 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq645 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq646 :)
                                         have qq649 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq648 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                         have qq650 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq635 OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq649
                                         have qq651 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq620 qq634 qq650
                                         let qq652 := qq523 + qq37
                                         let qq653 := OAI.NumberTheory.HeckeWeil.Money.scale 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 1 + qq453 + qq42
                                         have qq654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq108 qq9 qq6 qq101)
                                         have qq655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq653 _ qq654
                                         have qq656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq652 _ qq655
                                         let qq657 := OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646127040780583021549910652290741159331889152000
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1) + qq549
                                         have qq658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq657 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq548 qq42 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq453 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 60200307194480690000714555106016843292738152225098436243540649603738439524719959456895467520000000000000000060200307194480690000714555106016843292738741934446207323316571495504939060977205248 589709341873986357182028194679254310453248 _)))
                                         have qq659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq652 _ qq658
                                         have qq660 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq656 qq659
                                         have qq661 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713600000000000000000000448045910094871286571965569392616990646051557984823151296191352681822214780151136256 75482795759870253719299608918944551738015744
                                           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         have qq662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                           (OAI.NumberTheory.HeckeWeil.Money.scale 86844066927987146567678238756515930889697276724031212122822633588774436706174205794713599999999999999999992742406589201342966480502515822461049175568073171468484165389500866108959526806878523
                                           (log 1)) _ qq661
                                         have qq663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq549 _ qq662
                                         have qq664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq615 _ qq663
                                         have qq665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq652 _ qq664
                                         let qq666 := qq626 + qq652
                                         have qq667 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq666 (qq615 + qq657 + qq652) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq665
                                         have qq668 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq667
                                         have qq669 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq660 qq668
                                         have qq670 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq653 + qq11 + qq652) qq666 (qq6 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq669
                                         have qq671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq652 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 qq653 _ qq11 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ qq13 qq42 qq5
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 qq453 qq12 _ qq5 qq446)))
                                         have qq672 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq5
                                         have qq680 := fun (qq673 : 0 < qq7) (qq674 : 0 ≤ qq2) => have qq678 := (fun (qq675 : qq5 ≤ 0) => have qq676 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ qq675 qq674 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq676 qq673 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq678 :)
                                         have qq681 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq115
                                         have qq685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq450 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq19 qq143 qq21 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                         have qq686 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq43 _ qq685
                                         have qq687 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq19 + qq21) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq26 qq24
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6020030719448069000071455510601684329273815222509843624354064960373843952471995945689546752 589709341873986357182028194679254310453248 qq24))
                                         have qq688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq37 _ qq687
                                         have qq689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq43 _ qq688
                                         have qq690 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq2
                                         have qq698 := fun (qq691 : 0 < qq7) (qq692 : 0 ≤ qq5) => have qq696 := (fun (qq693 : qq2 ≤ 0) => have qq694 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ qq692 qq693 :);
                                           (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq694 qq691 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq696 :)
                                         have qq707 := fun (qq700 : qq404 ≤ qq23) (qq701 : qq2 ≤ qq404) => have qq705 := (fun (qq702 : qq23 < qq2) => have qq703 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq23 qq2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq23 qq409))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq2)) qq702) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq2 qq404
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq2)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq404
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq404 qq407)) qq701) :); have qq704 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq404 qq23
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq404 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq404 qq407)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq23
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq23 qq409)) qq700) qq703 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq704 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq705 :)
                                         have qq708 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq707 qq442 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ qq2 qq404 qq115 qq420) hi)
                                         have qq716 := fun (qq1 : (¬qq2 * log (Nat.cast 1 ^ 2 * qq3 + 1) ≤ qq3 :)) => have qq132 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq131 qq1 :);
                                           have qq133 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq132 :); have qq134 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq114 qq133 :);
                                           have qq135 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq134 :); have qq136 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq135 :);
                                           have qq137 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq100 qq112 qq136 :); have qq138 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq95 qq137 :);
                                           have qq226 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq138 qq225 :); have qq227 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq79 qq226 :);
                                           have qq514 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq498 qq499 qq133 qq513 :); have qq515 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq465 _ qq471 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq7 qq8 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq7) 1) qq466 qq514 :);
                                           have qq516 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq452 qq464 qq515 :); have qq517 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq445 qq516 :);
                                           have qq518 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq393 qq517 :); have qq544 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq543 qq510 qq133 :);
                                           have qq545 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq526 _ _ _ qq527 qq502 qq544 :); have qq546 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq520 qq525 qq545 :);
                                           have qq614 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq546 qq613 :); have qq682 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq680 qq134 qq681 :);
                                           have qq683 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq672 128 qq682 :); have qq684 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq670 qq671 qq683 :);
                                           have qq699 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq698 qq134 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq682) :);
                                           have qq709 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq690 _ _ _ qq402 qq699 qq708 :); have qq710 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq686 qq689 qq709 :);
                                           have qq711 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq684 qq710 :); have qq712 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq651 qq711 :);
                                           have qq713 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq614 qq712 :); have qq714 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq518 qq713 :);
                                           have qq715 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq227 qq714 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq715 :)
                                         exact Classical.byContradiction qq716))
  (suffices qqq0 : 4 * Nat.cast (ell u) ≤ ParamV.X u * R * Nat.cast (ell u) → ParamV.X u * R * Nat.cast (ell u) + log (Nat.cast (finrank ℂ ↥(AV.sec X 1 (ell u)))) + adelicCost ↥K + (2 * log (Nat.cast p.val) + 2 * log
     (Nat.cast q.val)) ≤ limit u R from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      let qq3 : ℝ := Nat.cast (ell u)
      have qq4 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
      have qq5 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq6 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq7 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ qq6
      let qq9 : ℝ := Nat.cast u.base.t
      let qq10 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq9
      have qq17 := fun (qq8 : qq10 ≤ 0) (qq11 : 0 < qq9) => have qq15 := (fun (qq12 : 0 < log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have qq13 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq12 qq11 :);
        (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ qq13 qq8 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq15 :)
      let qq19 : ℝ := Nat.cast (Param.r u.base)
      let qq20 := log qq19
      let qq21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq20
      let qq22 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq21
      let qq23 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq20
      let qq24 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq9)
      let qq30 := log qq9
      let qq37 := log qq10
      let qq38 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq37
      let qq39 := log qq20
      let qq40 := qq38 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq39 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
      have qq41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq41
      have qq43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq42
      have qq44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq40 _ qq43
      let qq45 := OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq40
      have qq46 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq45
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq40) 1 qq44
      have qq47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have qq48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ qq47
      have qq49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq48
      have qq50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq40 _ qq49
      have qq51 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 qq45
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 20000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq40)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq50
      have qq53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have qq54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq39) _ qq53
      have qq55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq38 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30) _ qq54
      have qq56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq55
      let qq59 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq39 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have qq60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have qq61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq60
      have qq62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq61
      have qq63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq38 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq30 + qq59) _ qq62
      have qq64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq59 qq30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ qq38 qq30 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq30)))
      have qq65 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq63 qq64
      have qq66 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 qq37
      have qq67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq30) _ qq66
      have qq68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq59 _ qq67
      have qq69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq68
      let qq71 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 qq37
      let qq72 := qq71 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq30 + qq59
      have qq73 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
      have qq74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq73
      have qq75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq74
      have qq76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq72 _ qq75
      let qq77 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq72
      have qq78 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 6931 qq77
        (OAI.NumberTheory.HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq72) 1 qq76
      have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq79
      have qq81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq80
      have qq82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq72 _ qq81
      let qq83 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999861370000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq72
      have qq84 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 10000 qq77 qq83 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq82
      have qq88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq88
      have qq90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq89
      have qq91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq72 _ qq90
      let qq92 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq72
      have qq93 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 10000 qq92 qq83 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq91
      have qq94 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
      have qq95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq94
      have qq96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq95
      have qq97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq72 _ qq96
      have qq98 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 6932 qq92
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq72) 1 qq97
      have qq100 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq30
      have qq101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq71 _ qq100
      have qq102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq39 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq101
      have qq103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq102
      have qq106 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 qq39
      have qq107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq106
      have qq108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq71 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30) _ qq107
      have qq109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq108
      let qq110 := qq71 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq39 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
      have qq111 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq111
      have qq113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq112
      have qq114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq110 _ qq113
      have qq115 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq110)
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + qq110) (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq114
      have qq116 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq115 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ qq110 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ qq61))
      have qq117 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq20
      have qq118 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq119 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq118 1
      have qq122 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq20
      have qq127 := fun (qq120 : 0 < qq21) => have qq125 := (fun (qq121 : qq20 ≤ 0) => have qq123 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq122 qq121 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq123 qq120 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq125 :)
      have qq131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30) _ qq66
      have qq132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq39 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq131
      have qq133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq132
      have qq134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq38 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 qq30) _ qq107
      have qq135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ qq134
      have qq136 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq10
      have qq144 := fun (qq18 : qq22 = qq23 → qq24 = qq10 → qq24 ≤ qq20 → 0 < qq10 → 0 < qq21) (qq25 : qq20 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq26 : qq10 ≤ qq20)
        (qq27 : qq24 ≤ qq20) (qq28 : qq24 = qq10) (qq29 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq30)
        (qq31 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
        (qq32 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq33 : log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (qq34 : OAI.NumberTheory.HeckeWeil.Money.scale 1
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (qq35 : qq22 = qq23) => have qq52 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq46 qq51 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq34) :); have qq57 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq50 qq56
        (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq33) :); have qq58 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq52 qq57 :); have qq85 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq78 qq84 qq32 :);
        have qq99 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq93 qq98 qq31 :); have qq104 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ qq72 _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ qq59 _ _ qq54)) qq103 qq29 :); have qq105 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq99 qq104 :); have qq142 := (fun (qq36 : 0 < qq10) =>
        have qq70 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq65 qq69 (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ qq9 qq36)) :);
        have qq86 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq70 qq85 :); have qq87 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq58 qq86 :); have qq128 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq127
        (qq18 qq35 qq28 qq27 qq36) :); have qq129 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq117 _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq119 qq128 qq25 :);
        have qq130 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq109 qq116 qq129 :); have qq137 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq136 _ _ _ qq117 qq36 qq26 :);
        have qq138 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq133 qq135 qq137 :); have qq139 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq130 qq138 :);
        have qq140 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq105 qq139 :); have qq141 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq87 qq140 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq141 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq142 :)
      let qq150 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq20
      let qq151 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq24
      let qq152 := qq150 + qq22 + qq151
      have qq153 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq152 (qq23 + qq22 + qq151) qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ qq23 qq22 qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20)))
      have qq154 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq152 (qq150 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq21 + qq151) qq21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq151 qq21
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq22 _ qq150 qq21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq21)))
      have qq158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq10
      have qq159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 qq24) _ qq158
      have qq160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq150 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq21) _ qq159
      have qq161 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq24
      have qq162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10) _ qq161
      have qq163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq150 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq21) _ qq162
      have qq167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq24) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq22 _ qq23 qq21
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq21))
      have qq168 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (qq23 + qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq24))
      have qq175 := fun (qq145 : qq22 = qq23) (qq146 : qq24 = qq10) (qq147 : qq24 ≤ qq20) (qq148 : 0 < qq10) => have qq155 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq145 :);
        have qq156 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq153 qq154 qq155 :); have qq157 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq146 :);
        have qq164 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq160 qq163 qq157 :); have qq165 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq156 qq164 :);
        have qq166 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq163 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq150 qq23 _ qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20))) qq147 :); have qq173 := (fun (qq149 : qq21 ≤ 0) => have qq169 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq167 qq168 qq149 :);
        have qq170 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq169 (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq10 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq151 _ qq10 qq159) qq148) :); have qq171 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq166 qq170 :);
        have qq172 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq165 qq171 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq172 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq173 :)
      have qq176 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq175
      let qq179 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0 * qq3)
      let qq180 := log qq3
      let qq182 := log (qq19 * qq3)
      let qq184 := log (R * (qq19 * qq3))
      let qq188 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq180 + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq184
      have qq189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
      let qq190 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq179
      have qq191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq190 _ qq189
      have qq192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R)) _ qq191
      have qq193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq188 _ qq192
      let qq194 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq182
      let qq195 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + qq194
      let qq196 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq195
      have qq197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq196 _ qq193
      let qq198 := qq188 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + (qq190 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
      have qq199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20) _ qq199
      have qq201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq195 _ qq200
      have qq202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq198 _ qq201
      let qq203 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20 + OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq204 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (qq196 + qq198) (qq203 + qq195 + qq198) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq202
      have qq205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq198 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq195 _ qq203 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq194 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
      have qq206 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq204 qq205
      have qq208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq179
      have qq209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ qq208
      have qq210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R)) _ qq209
      have qq211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq188 _ qq210
      let qq212 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + qq194
      let qq213 := qq203 + qq212
      have qq214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq213 _ qq211
      have qq215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq179) _ qq189
      have qq216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R)) _ qq215
      have qq217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq188 _ qq216
      have qq218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq213 _ qq217
      let qq219 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq179 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
      have qq220 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq180
      have qq221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq184) _ qq220
      have qq222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + qq219) _ qq221
      have qq223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq213 _ qq222
      have qq224 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq218 qq223
      let qq226 := qq188 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + qq219)
      have qq227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq226 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ qq203 qq212 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq150 _ _ qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq20)))
      have qq228 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq227 qq223
      let qq229 := qq150 + OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq230 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq182
      have qq231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ qq230
      have qq232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq229 _ qq231
      have qq233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq226 _ qq232
      let qq237 := qq229 + qq212
      have qq238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log R)
      have qq239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq219 _ qq238
      have qq240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq188 _ qq239
      have qq241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq237 _ qq240
      have qq242 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq241 qq233
      have qq243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq184
      have qq244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq180) _ qq243
      have qq245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R) + qq219) _ qq244
      have qq246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq237 _ qq245
      have qq248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
      have qq249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq194 _ qq248
      have qq250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq229 _ qq249
      have qq251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq180 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq184 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R) + qq219)) _ qq250
      let qq254 := qq229 + qq195
      have qq255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ qq208
      have qq256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R)) _ qq255
      have qq257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq188 _ qq256
      have qq258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq254 _ qq257
      let qq260 := qq188 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + (qq190 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
      have qq261 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (qq150 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq195 + qq260) (qq254 + qq260) (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ qq254 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ qq229 qq195 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ qq150 _ qq199)))
      have qq262 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq20
      have qq263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq262
      have qq264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq195 _ qq263
      have qq265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq260 _ qq264
      have qq272 := fun (qq177 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (qq178 : qq179 = log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) + qq180) (qq181 : qq182 = qq20 + qq180) (qq183 : qq184 = log R + qq182) (qq185 : log 1 ≤ log R) (qq186 : qq184 < qq179) =>
        have qq207 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq197 qq206 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq177) :); have qq225 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq214 qq224
        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq qq179 _ qq178) :); have qq234 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq228 qq233 (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq182 _ qq181) :);
        have qq235 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq225 qq234 :); have qq236 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq207 qq235 :); have qq247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq242 qq246
        (@OAI.NumberTheory.HeckeWeil.Money.flipEq qq184 _ qq183) :); have qq252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq251 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ qq239)) qq185 :); have qq253 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq247 qq252 :); have qq259 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq226 _ _ qq184 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq188 _ _ qq184 qq244)) qq258 qq186 :); have qq270 := (fun (qq187 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < qq20) => have qq266 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq261 qq265 qq187 :); have qq267 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq259 qq266 :);
        have qq268 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq253 qq267 :); have qq269 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq236 qq268 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq269 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq270 :)
      have qq273 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
      have qq274 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
      have qq275 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq274 hr
      have qq276 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq19
      have qq277 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq276
      have qq278 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
      have qq279 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq278
      have qq280 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ qq277 qq279
      have qq281 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ qq275 qq280
      have qq282 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
      have qq283 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq282 qq278
      have qq284 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.X u * R * qq3) _ _ qq283 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq3 qq3
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq19 R) qq278) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass R qq19 qq3))
      have qq289 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have qq290 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq9 qq289
      have qq291 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have qq292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq291 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq9 qq9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq9)))
      have qq293 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq276 qq292
      have qq294 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq293 (Param.r_eq u.base)
      have qq295 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq294
      have qq296 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq290 qq295
      have qq299 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 3 0 qq3
      have qq304 := fun (qq297 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0 * qq3) => have qq302 := (fun (qq298 : qq3 ≤ 0) => have qq300 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq299 qq298 :);
        (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq300 qq297 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq302 :)
      have qq308 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
      have qq314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq10
      have qq315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq24) _ qq314
      have qq316 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20) _ qq315
      have qq317 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq24
      have qq318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10) _ qq317
      have qq319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20) _ qq318
      have qq325 := fun (qq310 : qq24 = qq10) (qq311 : qq24 ≤ qq20) => have qq313 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq310 :); have qq320 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq316 qq319 qq313 :);
        have qq323 := (fun (qq312 : qq20 < qq10) => have qq321 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq24 qq20 qq319 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20)) qq311) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq20 qq10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20)) qq316 qq312) :); have qq322 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq320 qq321 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq322 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq323 :)
      have qq326 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq9 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq327 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq326 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq289)
      have qq328 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq290 qq295
      have qq329 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq325 qq327 qq328
      have qq330 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have qq331 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have qq332 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq333 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have qq334 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq333 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have qq335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq331 qq334
      have qq336 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq335 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have qq337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq330 qq336
      have qq338 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq337
      have qq339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq9
      have qq340 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq338 qq339
      have qq341 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq340 (Param.t_big u.base)
      have qq342 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) qq341
      have qq343 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have qq344 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq20
      have qq350 := fun (qq1 : ¬4 * qq3 ≤ ParamV.X u * R * qq3) => have qq285 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq284 qq1 :); have qq286 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq285 :);
        have qq287 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq281 qq286 :); have qq288 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq287 :); have qq305 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq304 qq287 :);
        have qq306 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq296 qq305 :); have qq307 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq306 :);
        have qq309 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq272 qq273 qq288 qq307 (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP R _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulPP R _
        (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ R OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr) qq306)) qq308 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulPP R _
        (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ R OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr) qq306) qq286) :);
        have qq345 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq144 qq176 qq309 qq329 qq328 qq327 qq342 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower (@log_exp _) qq343 qq344 :);
        have qq346 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq17 qq345 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ qq9 (@exp_pos _) qq341) :); have qq347 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq346 :); have qq348 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq5 qq347 :); have qq349 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq4 qq348 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq349 :)
      exact qqq0 (Classical.byContradiction qq350)); intro hcost)
  (suffices qqq0 : 2 * log (Nat.cast p.val) ≤ Nat.cast (ell u) → ParamV.X u * R * Nat.cast (ell u) + log (Nat.cast (finrank ℂ ↥(AV.sec X 1 (ell u)))) + adelicCost ↥K + (2 * log (Nat.cast p.val) + 2 * log (Nat.cast q.val)) ≤ limit u R from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let qq3 := log (Nat.cast p.val)
      let qq4 : ℝ := Nat.cast u.base.t
      let qq5 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq4
      let qq6 := OAI.NumberTheory.HeckeWeil.Money.scale 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq5
      let qq7 := log qq3
      let qq8 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq7
      let qq9 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * qq3
      let qq10 := log qq9
      let qq11 := qq8 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq10
      let qq12 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq11
      let qq13 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6 + qq12
      let qq14 : ℝ := Nat.cast (Param.r u.base)
      let qq15 := log qq14
      let qq16 := OAI.NumberTheory.HeckeWeil.Money.scale 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq15 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      let qq17 := log (ParamV.P u)
      have qq18 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999989159012128739205680213041056752782904865587200 qq17
      have qq19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ qq18
      have qq20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq16 _ qq19
      have qq21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq13 _ qq20
      let qq22 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u)
      let qq23 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq22
      let qq24 := log (ParamV.P u ^ 300)
      let qq25 := qq23 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq24
      let qq26 := log (qq14 ^ 100)
      let qq27 := OAI.NumberTheory.HeckeWeil.Money.scale 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq26
      let qq28 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq15)
      let qq29 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq17) + qq28
      let qq30 := qq27 + qq29
      let qq31 := qq25 + qq30
      let qq32 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq4)
      let qq33 := OAI.NumberTheory.HeckeWeil.Money.scale 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq32
      let qq34 := qq33 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq35 := log qq5
      let qq36 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq35
      let qq37 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log qq4)
      let qq38 := qq37 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      let qq39 := qq36 + qq38
      let qq40 := qq34 + qq39
      let qq41 := qq31 + qq40
      have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq41 _ qq21
      let qq43 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq17
      let qq44 := qq43 + qq16 + qq13
      let qq45 := OAI.NumberTheory.HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999989159012128739205680213041056752782904865587200 qq17
      let qq46 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + qq45 + qq16 + qq13 + qq41
      have qq47 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 300 (qq44 + qq41) qq46 qq17 qq42
      have qq48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq40 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq25 _ qq30 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ qq23 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq24)))
      have qq49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq44 _ qq48
      have qq50 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
      have qq51 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq47 qq49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq50)
      have qq52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq13 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 _ qq16 qq43 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 _ _ _ qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq15)))
      let qq53 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq24
      let qq54 := qq23 + qq53
      let qq55 := qq54 + qq30
      let qq56 := qq55 + qq40
      have qq57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq56 _ qq52
      let qq58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq15
      let qq59 := qq58 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      let qq60 := qq43 + qq59 + qq13
      have qq61 := OAI.NumberTheory.HeckeWeil.Money.payScale 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 100 (qq60 + qq56)
        (qq44 + qq56) qq15 qq57
      have qq62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq40 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq30 _ qq54 qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq27 _ qq29 qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq26)))
      have qq63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq60 _ qq62
      have qq64 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq14 100
      have qq65 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq61 qq63 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq64)
      have qq66 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq51 qq65
      have qq67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq13 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq43 qq59 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
      let qq68 := OAI.NumberTheory.HeckeWeil.Money.scale 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978390297509953483322557995173127213923698733686 qq26 + qq29
      let qq69 := qq54 + qq68
      let qq70 := qq69 + qq40
      have qq71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq70 _ qq67
      let qq72 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq17
      let qq73 := qq72 + qq59
      let qq74 := qq73 + qq13
      let qq75 := qq74 + qq70
      have qq76 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq75 (qq60 + qq70) 1 qq71
      have qq77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq13 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq59 _ qq72 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq58 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
      have qq78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq70 _ qq77
      have qq79 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq75 (qq72 + (qq58 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq13 + qq70)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq78
      have qq80 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq76 qq79 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
        (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      have qq81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq34 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq38 _ qq36 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq37 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
      have qq82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq69 _ qq81
      have qq83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq74 _ qq82
      have qq84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq78 qq83 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
      have qq85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
      have qq86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq85
      have qq87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6) _ qq86
      have qq88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq87
      let qq89 := qq36 + (qq37 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
      let qq90 := qq69 + (qq34 + qq89)
      have qq91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq90 _ qq88
      have qq92 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
      have qq93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) qq91 qq92
      have qq94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq84 qq93
      have qq95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq80 qq94
      have qq96 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq66 qq95
      let qq97 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + qq11
      have qq98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq5
      have qq99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq98
      have qq100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq97 _ qq99
      have qq101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq100
      have qq102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq90 _ qq101
      have qq103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq69 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq34 _ qq89 qq32
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq33 _ _ qq32
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq32)))
      let qq104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq5
      let qq105 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
      have qq106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq73 + (qq105 + qq97)) _ qq103
      have qq107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have qq109 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq107 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq108)
      have qq110 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq109
      have qq111 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq102 qq106 qq110
      have qq112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ qq8 qq10
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq10))
      have qq113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq105 _ qq112
      have qq114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq113
      let qq115 := OAI.NumberTheory.HeckeWeil.Money.scale 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997839029750995348332255799517312721392369873368600 qq32
      let qq116 := qq115 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq117 := qq116 + qq89
      let qq118 := qq69 + qq117
      have qq119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq118 _ qq114
      let qq120 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10
      let qq121 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + (qq8 + qq120)
      have qq122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq104 _ qq122
      have qq124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq123
      have qq125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq124
      have qq126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq118 _ qq125
      let qq127 := OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999968252335731010283235794075875830889407578112 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
      have qq128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq8 _ qq120 qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq7))
      have qq129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq127 _ qq128
      have qq130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq129
      have qq131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq118 _ qq130
      have qq132 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq126 qq131
      have qq133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
      have qq134 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq133
      have qq135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have qq136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
      have qq137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq135 qq136
      have qq138 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq137 qq133
      have qq146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq117 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq54 qq68 qq22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq23 qq53 qq22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq22)))
      let qq147 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
        (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 qq7 + qq120)
      have qq148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq73 + (qq127 + qq147)) _ qq146
      have qq149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq127 _ qq147 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ qq104 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999968252335731010283235794075875830889407578112 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _)))
      let qq150 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq22 + qq53 + qq68
      let qq151 := qq150 + qq117
      have qq152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq151 _ qq149
      let qq153 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
      let qq154 := qq153 + qq147
      have qq155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq72 _ qq59 qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ _ qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq17)))
      have qq156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq151 _ qq155
      have qq157 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq152 qq156
      have qq160 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 qq3
      have qq165 := fun (qq158 : 0 < qq9) => have qq163 := (fun (qq159 : qq3 ≤ 0) => have qq161 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq160 qq159 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq161 qq158 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq163 :)
      have qq167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have qq168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq135 qq167
      have qq169 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq136 qq168
      have qq170 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq169 hp
      have qq175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have qq176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq115 _ qq175
      have qq177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq36 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq4) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ qq176
      have qq178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq177
      let qq179 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq17
      let qq180 := qq179 + qq59 + qq154
      have qq181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq178
      have qq182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log qq4)
      have qq183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq182
      have qq184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq36 _ qq183
      have qq185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq116 _ qq184
      have qq186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq185
      have qq187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq186
      have qq188 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq181 qq187
      let qq189 := qq115 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have qq190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq35
      have qq191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq4) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq190
      have qq192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq191
      have qq193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq192
      have qq194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq193
      have qq204 := fun (qq195 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq196 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq198 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq195 :);
        have qq199 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) qq196 :); have qq202 := (fun (qq197 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq200 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq199
        (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq197) :); have qq201 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq198 qq200 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq201 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq202 :)
      have qq205 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq204 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq206 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have qq207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have qq208 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq209 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have qq210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq209 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have qq211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq207 qq210
      have qq212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq211 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have qq213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq206 qq212
      have qq214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq213
      have qq215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq4
      have qq216 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq214 qq215
      have qq217 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq216 (Param.t_big u.base)
      have qq218 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq217
      have qq219 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq205 qq218
      have qq220 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq219
      have qq221 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq220
      have qq222 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq188 qq194 qq221
      have qq223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have qq224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq4)) _ qq223
      have qq225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq35) _ qq224
      have qq226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq225
      have qq227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq226
      have qq228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq227
      have qq229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq182
      have qq230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq35) _ qq229
      have qq231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq189 _ qq230
      have qq232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq231
      have qq233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq232
      have qq234 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq228 qq233 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ qq4 (@exp_pos _) qq217)
      have qq235 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq222 qq234
      have qq239 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq32
      have qq240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq239
      have qq241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq35 + qq38) _ qq240
      have qq242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq150 _ qq241
      have qq243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq180 _ qq242
      have qq244 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq15
      have qq245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq244
      have qq246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq179 _ qq245
      have qq247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq154 _ qq246
      let qq248 := qq33 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let qq249 := qq248 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq35 + qq38)
      let qq250 := qq150 + qq249
      have qq251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq250 _ qq247
      have qq252 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq4 qq108
      have qq253 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq14
      have qq254 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have qq255 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq254 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq4 qq4 qq135 qq215))
      have qq256 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq253 qq255
      have qq257 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq256 (Param.r_eq u.base)
      have qq258 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq257
      have qq259 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq252 qq258
      have qq260 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq243 qq251 qq259
      have qq261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq249 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq54 qq68 qq22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq23 qq53 qq22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq22)))
      let qq262 := qq179 + qq16
      let qq263 := qq153 + qq121
      let qq264 := qq262 + qq263
      have qq265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq264 _ qq261
      have qq269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq54 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq27 _ qq29 qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq26))
      have qq270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq249 _ qq269
      have qq271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq264 _ qq270
      have qq272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq263 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq179 _ qq16 qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 _ _ _ qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 1271805346367007507194362595276233690316799999999999999999999999999999999999999999999999999999999989195148754976741661278997586563606961849366843 qq17)))
      let qq273 := qq55 + qq249
      have qq274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq273 _ qq272
      have qq275 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq252 qq258
      have qq276 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 qq275
      have qq277 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have qq278 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq277 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq14 qq14 _ _ qq253 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq14 99))
      have qq279 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq278 qq167
      have qq280 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq279 (@And.left _ _ (@ParamV.P_bounds u))
      have qq281 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq276 qq280
      have qq282 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq271 qq274 qq281
      let qq283 := OAI.NumberTheory.HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999989159012128739205680213041056752782904865585467 qq17
      let qq284 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + qq283 + qq16
      have qq285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq284 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq153 _ qq121 qq5
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 qq104 qq6 _ qq5 qq98))
      have qq286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq273 _ qq285
      have qq287 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 127180534636700750719436259527623369031679999999999999999999999999999999999999999999999999999999998919514875497674166127899758656360696184936684300 _) qq286 qq219
      let qq288 := qq284 + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6 + qq121)
      have qq289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq288 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq249 qq55 qq35
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq39 _ qq248 qq35 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq36 _ qq38 qq35 qq190)))
      have qq290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq54 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq29 _ qq27 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq28 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
      let qq291 := qq248 + qq39
      have qq292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq291 _ qq290
      have qq293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq288 _ qq292
      have qq294 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq5
      have qq295 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq15
      have qq300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq5)
      have qq301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq15) _ qq300
      have qq302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq15) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq104 qq32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq32))
      have qq308 := fun (qq296 : qq32 = qq5) (qq297 : qq32 ≤ qq15) => have qq299 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq296 :); have qq303 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq301 qq302 qq299 :);
        have qq306 := (fun (qq298 : qq15 < qq5) => have qq304 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq32 qq15 qq302 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq15)) qq297) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq15 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq15)) qq301 qq298) :); have qq305 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq303 qq304 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq305 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq306 :)
      have qq309 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq308 qq109 qq259
      have qq310 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq294 _ _ _ qq295 qq219 qq309
      have qq311 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq289 qq293 qq310
      have qq312 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq287 qq311
      have qq313 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq282 qq312
      have qq315 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248 3538256051243918143092169168075525862719488
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq6 _ qq315
      have qq317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq316
      have qq318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq284 _ qq317
      let qq319 := qq55 + qq291
      have qq320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq319 _ qq318
      let qq321 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6
      let qq322 := qq284 + (qq321 + qq121)
      have qq323 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (qq322 + qq319) (qq288 + qq319) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq320
      have qq324 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq323 qq293
      have qq325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq54 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq29 _ qq27 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
      have qq326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq291 _ qq325
      have qq327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq322 _ qq326
      have qq328 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq17
      let qq330 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq15
      have qq332 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq15
      have qq337 := fun (qq329 : 0 < qq330) => have qq335 := (fun (qq331 : qq15 ≤ 0) => have qq333 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq332 qq331 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq333 qq329 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq335 :)
      let qq339 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq330
      let qq340 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq15
      let qq345 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq5 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq32
      let qq346 := qq58 + qq339 + qq345
      have qq347 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq346 (qq340 + qq339 + qq345) qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq58 qq340 qq339 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq15)))
      have qq348 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq346 (qq58 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq330 + qq345) qq330 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq345 qq330
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq339 _ qq58 qq330 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq330)))
      have qq352 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq5
      have qq353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 qq32) _ qq352
      have qq354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq58 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq330) _ qq353
      have qq355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq58 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq330) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ qq104 qq32
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq32))
      have qq365 := fun (qq338 : qq339 = qq340) (qq341 : qq32 = qq5) (qq342 : qq32 ≤ qq15) (qq343 : 0 < qq5) => have qq349 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq338 :);
        have qq350 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq347 qq348 qq349 :); have qq351 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq341 :);
        have qq356 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq354 qq355 qq351 :); have qq357 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq350 qq356 :);
        have qq358 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq355 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq58 qq340 _ qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq15))) qq342 :); have qq363 := (fun (qq344 : qq330 ≤ 0) => have qq359 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq345 qq330 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq339 _ qq340 qq330 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq330)))
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) qq344 :); have qq360 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq345 _ qq5 qq353) qq343) qq359 :); have qq361 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq358 qq360 :);
        have qq362 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq357 qq361 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq362 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq363 :)
      have qq366 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq15
      have qq367 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq365 qq366 qq109 qq259 qq219
      have qq368 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq337 qq367
      let qq375 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq17
      let qq376 := qq375 + qq58
      let qq377 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq26
      let qq378 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq5 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq32)
      let qq379 := qq375 + qq340
      let qq380 := qq379 + qq378
      have qq381 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq376 + qq378) qq380 qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq58 qq340 _ qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq15)))
      have qq382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq26
      have qq383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq32) _ qq382
      have qq384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq5) _ qq383
      have qq385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq376 _ qq384
      have qq388 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 qq32
      have qq389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26) _ qq388
      have qq390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq104 _ qq389
      have qq391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq376 _ qq390
      let qq397 := qq375 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq15
      have qq398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq397 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq104 qq26 qq383)
      have qq399 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq17
      have qq400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq15) _ qq399
      have qq401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq104 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq32)) _ qq400
      have qq403 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq15 + (qq104 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq32)))
      have qq404 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq5
      have qq405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq32) _ qq404
      have qq406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq15) _ qq405
      have qq408 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 qq15
      have qq409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq375 _ qq408
      have qq410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq378 _ qq409
      have qq411 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (qq397 + qq378) qq380 qq15 qq410
      have qq418 := fun (qq369 : qq26 = qq340) (qq370 : qq32 = qq5) (qq371 : qq32 ≤ qq15) (qq372 : qq26 ≤ qq17) (qq373 : 0 < qq5) => have qq386 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq369 :);
        have qq387 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq381 qq385 qq386 :); have qq392 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq370 :); have qq393 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ qq376 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq104 _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq5))) qq391 qq392 :);
        have qq394 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq391 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq376 _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq58 _ qq375 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq15))) qq371 :); have qq395 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq393 qq394 :); have qq396 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq387 qq395 :);
        have qq402 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq398 qq401 qq372 :); have qq407 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq403 qq406 qq373 :); have qq416 := (fun
        (qq374 : qq17 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 qq15) => have qq412 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq397 _ qq378 qq17 qq400) qq411 qq374 :);
        have qq413 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq407 qq412 :); have qq414 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq402 qq413 :); have qq415 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq396 qq414 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq415 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq416 :)
      have qq419 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq418 qq64 qq109 qq259 qq281 qq219
      have qq420 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 qq15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq15 _ qq295 6) _ _ _ qq328 qq368 qq419
      have qq421 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq324 qq327 qq420
      have qq422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq27 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log qq17) + qq28)) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq53 qq23 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq24))
      have qq423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq291 _ qq422
      have qq424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq322 _ qq423
      have qq425 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u ^ 300 :)
      have qq426 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq9
      have qq427 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq276 qq280
      have qq428 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 qq427
      have qq433 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u ^ 300 :)
      have qq434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast (ell u))) _ qq433
      have qq435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq9) _ qq434
      have qq436 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ell u))
      have qq437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u ^ 300) :) _ qq436
      have qq438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq9) _ qq437
      have qq444 := fun (qq429 : (Nat.cast (ell u) = ParamV.P u ^ 300 :)) (qq430 : Nat.cast (ell u) < qq9) => have qq432 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq429 :);
        have qq439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq435 qq438 qq432 :); have qq442 := (fun (qq431 : (qq9 ≤ ParamV.P u ^ 300 :)) => have qq440 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ qq9 qq438 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq9)) qq430) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq9 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq9)) qq435 qq431) :); have qq441 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq439 qq440 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq441 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq442 :)
      have qq445 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
      have qq446 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
      have qq447 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq167 qq446
      have qq448 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
      have qq449 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq447 qq448
      have qq450 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq445 qq449
      have qq451 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ qq133 qq450
      have qq452 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq451 (ell_eq u)
      have qq457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq29 _ qq27 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
      have qq458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq291 _ qq457
      let qq459 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000004060249202100637746044985815875858299092992 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6
      let qq460 := qq459 + qq97
      let qq461 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq283 + qq16 + qq460
      have qq462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq461 _ qq458
      have qq463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
      have qq464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq283 _ qq463
      have qq465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq16 _ qq464
      have qq466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq460 _ qq465
      let qq467 := qq25 + (qq27 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log qq17) + qq28)) + qq291
      have qq468 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq467 _ qq466
      have qq469 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq462 qq468
      have qq470 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999928577453442230384026745376896931306561077248 75482795759870253719299608918944551738015744
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq6 _ qq470
      have qq472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq97 _ qq471
      have qq473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq284 _ qq472
      have qq474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq467 _ qq473
      let qq475 := qq284 + (qq321 + qq97) + qq467
      have qq476 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq475 (qq284 + qq460 + qq467) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq474
      have qq477 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq476
      have qq478 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq469 qq477
      let qq479 := qq31 + qq291
      have qq480 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq461 + qq479) qq475 (log qq17 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq478
      have qq481 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999989159012128739205680213041056752782904865585467 1733 qq17
      have qq482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq481
      have qq483 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq16 _ qq482
      have qq484 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq460 _ qq483
      have qq485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq479 _ qq484
      let qq492 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq5 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq32)
      let qq493 := qq379 + qq492
      have qq494 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq376 + qq492) qq493 qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq376 qq379 _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq58 qq340 qq375 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq15)))
      have qq497 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 qq32
      have qq498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq26) _ qq497
      have qq499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq104 _ qq498
      have qq500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq376 _ qq499
      let qq506 := qq375 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq15
      have qq507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq32) _ qq382
      have qq508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq104 _ qq507
      have qq509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq506 _ qq508
      have qq510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq15) _ qq399
      have qq511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq104 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq32)) _ qq510
      have qq513 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq15 + (qq104 + (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq32)))
      have qq514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq5
      have qq515 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq377 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq32) _ qq514
      have qq516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq15) _ qq515
      have qq518 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 qq15
      have qq519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq375 _ qq518
      have qq520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq492 _ qq519
      have qq521 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (qq506 + qq492) qq493 qq15 qq520
      have qq528 := fun (qq486 : qq26 = qq340) (qq487 : qq32 = qq5) (qq488 : qq32 ≤ qq15) (qq489 : qq26 ≤ qq17) (qq490 : 0 < qq5) => have qq495 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq486 :);
        have qq496 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq494 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq492 _ qq376 qq26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq377 _ _ qq26 qq382))) qq495 :); have qq501 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq487 :); have qq502 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ qq376 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq104 _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq5))) qq500 qq501 :);
        have qq503 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq500 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq376 _ _ qq15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 qq58 _ qq375 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq15))) qq488 :); have qq504 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq502 qq503 :); have qq505 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq496 qq504 :);
        have qq512 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq509 qq511 qq489 :); have qq517 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq513 qq516 qq490 :); have qq526 := (fun
        (qq491 : qq17 < OAI.NumberTheory.HeckeWeil.Money.scale 32 qq15) => have qq522 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq506 _ qq492 qq17 qq510) qq521 qq491 :);
        have qq523 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq517 qq522 :); have qq524 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq512 qq523 :); have qq525 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq505 qq524 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq525 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq526 :)
      have qq529 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq528 qq64 qq109 qq259 qq281 qq219
      have qq530 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 qq15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq15 _ qq295 5) _ _ _ qq328 qq368 qq529
      have qq531 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq328 128 qq530
      have qq532 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq480 qq485 qq531
      let qq533 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + qq45 + qq16
      have qq534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq533 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 qq459 _ qq12 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ qq6 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000004060249202100637746044985815875858299092992 1179418683747972714364056389358508620906496 _)))
      have qq535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq479 _ qq534
      let qq536 := qq533 + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000005239667885848610460409042205234366919999488 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq6 + qq12)
      have qq537 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq533 + (qq459 + qq12) + qq479) (qq536 + qq479) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq535
      have qq538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq33 _ qq175)
      have qq539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq31 _ qq538
      have qq540 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq536 _ qq539
      have qq541 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq537 qq540
      have qq542 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq543 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq542 2
      let qq556 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq7 + (OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq22)
      let qq557 := OAI.NumberTheory.HeckeWeil.Money.scale 264973800 qq32
      let qq558 := OAI.NumberTheory.HeckeWeil.Money.scale 2649738 qq26 + qq557
      let qq559 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq24 + qq558
      let qq560 := qq556 + qq559
      have qq561 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2658600 qq17
      have qq562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ qq561
      let qq563 := OAI.NumberTheory.HeckeWeil.Money.scale 264973800 qq15
      let qq564 := OAI.NumberTheory.HeckeWeil.Money.scale 264973800 qq5
      let qq565 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq564
      let qq566 := qq563 + qq565
      have qq567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq566 _ qq562
      have qq568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq560 _ qq567
      let qq569 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq17
      let qq570 := qq569 + qq566
      have qq571 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 300 (qq570 + qq560) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2658600 qq17 + qq566 + qq560) qq17 qq568
      have qq572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq570 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 qq559 _ qq556 qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ qq558 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 qq24)))
      let qq575 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 qq24
      let qq576 := qq575 + qq558
      let qq577 := qq556 + qq576
      have qq578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq577 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 _ qq566 qq569 qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 264973800 qq58 qq563 qq565 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 264973800 qq15)))
      let qq579 := qq569 + (qq58 + qq565)
      have qq580 := OAI.NumberTheory.HeckeWeil.Money.payScale 2649738 100 (qq579 + qq577) (qq570 + qq577) qq15 qq578
      have qq581 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq556 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2649738 qq558 _ qq575 qq26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2649738 _ _ qq557 qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2649738 2649738 qq26)))
      have qq582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq579 _ qq581
      have qq585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq569 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 _ qq565 qq58 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 qq104 qq564 _ qq5
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 264973800 qq5)))
      let qq586 := OAI.NumberTheory.HeckeWeil.Money.scale 5299476 qq26
      let qq587 := qq575 + (qq586 + qq557)
      have qq588 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq556 + qq587) _ qq585
      have qq589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq556 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 _ _ qq575 qq32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 qq557 _ qq586 qq32
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 264973800 264973800 qq32)))
      let qq590 := qq569 + (qq58 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104))
      have qq591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq590 _ qq589
      let qq596 := qq575 + (qq586 + OAI.NumberTheory.HeckeWeil.Money.scale 529947600 qq32)
      have qq597 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 qq10
      have qq598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq22) _ qq597
      have qq599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq7) _ qq598
      have qq600 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq596 _ qq599
      have qq601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq590 _ qq600
      have qq602 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq603 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq104 _ qq602
      have qq604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq58 _ qq603
      have qq605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq569 _ qq604
      let qq606 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq7 + (qq120 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq22)
      have qq607 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq606 + qq596) _ qq605
      let qq608 := qq569 + (qq58 + (OAI.NumberTheory.HeckeWeil.Money.scale 36586 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104))
      have qq609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq608 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 qq606 _ qq596 qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ _ qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 qq7)))
      have qq610 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq607 qq609
      have qq612 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 qq7) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ qq120 qq22
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 qq22))
      have qq613 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq596 _ qq612
      have qq614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq608 _ qq613
      have qq615 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36586 8862 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq616 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq104 _ qq615
      have qq617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq58 _ qq616
      have qq618 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq569 _ qq617
      let qq619 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 qq7 + (qq120 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq22)
      let qq620 := qq619 + qq596
      have qq621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq620 _ qq618
      have qq622 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 qq17
      have qq623 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ qq622
      let qq624 := qq58 + (OAI.NumberTheory.HeckeWeil.Money.scale 45448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104)
      have qq625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq624 _ qq623
      have qq626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq620 _ qq625
      have qq627 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq621 qq626
      have qq630 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
      have qq631 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq17) _ qq630
      have qq632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq624 _ qq631
      have qq633 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq620 _ qq632
      let qq634 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq17
      let qq635 := qq634 + qq624 + qq620
      have qq636 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 qq635 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq17 + qq624 + qq620) 1 qq633
      have qq637 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 45448 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq104 _ qq637
      have qq639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq58 _ qq638
      have qq640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq634 _ qq639
      have qq641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq620 _ qq640
      let qq642 := OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq104
      let qq643 := qq634 + (qq58 + qq642)
      have qq644 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 qq635 (qq643 + qq620) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq641
      have qq649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq619 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 _ _ qq575 qq32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 qq557 _ qq586 qq32
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 264973800 264973800 qq32)))
      have qq650 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq643 _ qq649
      have qq651 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq619 + qq587) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 _ _ qq634 qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 264973800 qq58 qq563 qq642 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 264973800 qq15)))
      let qq653 := qq634 + (qq563 + qq642)
      have qq654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq653 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ qq619 qq587 qq7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ _ qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 qq7)))
      have qq655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8862 qq7) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ qq120 qq22 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 qq22))
      have qq656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq587 _ qq655
      have qq657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq653 _ qq656
      have qq659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq606 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2649738 qq558 _ qq575 qq26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2649738 _ qq586 qq557 qq26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2649738 2649738 qq26)))
      have qq660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq653 _ qq659
      let qq661 := qq606 + qq576
      have qq662 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 2649738 qq17
      have qq663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ qq662
      have qq664 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq563 + qq642) _ qq663
      have qq665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq661 _ qq664
      let qq669 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2658600 qq17
      have qq670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq669 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 qq642 _ qq563 qq5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 264973800 qq104 qq564 _ qq5
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 264973800 qq5)))
      have qq671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq661 _ qq670
      have qq673 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 qq24
      have qq674 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq558 _ qq673
      have qq675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq606 _ qq674
      let qq676 := qq669 + (qq563 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq564))
      have qq677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq676 _ qq675
      have qq679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq669 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 qq565 _ qq563 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ qq564 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
      have qq680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq560 _ qq679
      have qq681 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (qq669 + qq566 + qq560) (qq676 + qq560) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq680
      have qq689 := fun (qq544 : qq24 = OAI.NumberTheory.HeckeWeil.Money.scale 300 qq17) (qq545 : qq26 = qq340) (qq546 : qq32 = qq5) (qq547 : qq10 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + qq7) (qq548 : qq22 = log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + qq17) (qq549 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        (qq550 : qq32 ≤ qq15) (qq551 : qq7 ≤ qq22) (qq552 : qq26 ≤ qq17) (qq553 : 0 < qq5) (qq554 : qq24 < qq10) => have qq573 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq544 :);
        have qq574 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq571 qq572 qq573 :); have qq583 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq545 :);
        have qq584 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq580 qq582 qq583 :); have qq592 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq546 :);
        have qq593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq588 qq591 qq592 :); have qq594 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq584 qq593 :);
        have qq595 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq574 qq594 :); have qq611 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq601 qq610 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq qq10 _ qq547) :);
        have qq628 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq548 :); have qq629 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq614 qq627 qq628 :);
        have qq645 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq636 qq644 qq549 :); have qq646 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq629 qq645 :);
        have qq647 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq611 qq646 :); have qq648 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq595 qq647 :);
        have qq652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq650 qq651 qq550 :); have qq658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq654 qq657 qq551 :);
        have qq666 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq660 qq665 qq552 :); have qq667 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq658 qq666 :);
        have qq668 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq652 qq667 :); have qq672 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 264973800 _) qq671 qq553 :);
        have qq678 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq677 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ qq560 qq676 qq10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 qq606 qq556 qq559 qq10 qq599)) qq554 :);
        have qq687 := (fun (qq555 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq682 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq681
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ qq560 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 qq669 _ qq566 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ qq630))) qq555 :);
        have qq683 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq678 qq682 :); have qq684 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq672 qq683 :); have qq685 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq668 qq684 :);
        have qq686 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq648 qq685 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq686 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq687 :)
      have qq693 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq6 _ qq693
      have qq695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq12 _ qq694
      have qq696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq533 _ qq695
      have qq697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq41 _ qq696
      let qq698 := qq533 + qq13 + qq41
      have qq699 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq698 (qq536 + qq41) (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq697
      have qq700 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
      have qq701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq45 _ qq700
      have qq702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq16 _ qq701
      have qq703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq13 _ qq702
      have qq704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq41 _ qq703
      have qq705 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq698 qq46 1 qq704
      have qq706 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq699 qq705 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq712 := fun (qq1 : ¬2 * qq3 ≤ Nat.cast (ell u)) => have qq139 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq138 qq1 :); have qq140 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq139 :);
        have qq141 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq134 qq140 :); have qq142 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq141 :); have qq143 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq142 :);
        have qq144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq119 qq132 qq143 :); have qq145 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq111 qq144 :);
        have qq166 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq165 qq141 :); have qq171 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq166 qq170 :); have qq172 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq171 :);
        have qq173 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq172 :); have qq174 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq148 qq157 qq173 :);
        have qq236 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq174 qq235 :); have qq237 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq145 qq236 :); have qq238 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq96 qq237 :);
        have qq266 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq166 qq170 :); have qq267 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ qq250 qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ qq154 _ qq7
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq121 qq147 qq153 qq7 qq128))) qq265 qq266 :);
        have qq268 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq260 qq267 :); have qq314 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq268 qq313 :);
        have qq453 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq444 qq452 qq140 :); have qq454 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq425 _ _ _ qq426 qq428 qq453 :);
        have qq455 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq424
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq322 _ _ qq10
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ qq284 qq10
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 qq121 qq97 qq321 qq10 qq112))) qq454 :);
        have qq456 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq421 qq455 :);
        have qq690 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq689 qq50 qq64 qq109 qq142 qq172 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower qq259 qq266 qq281 qq219 qq454 :);
        have qq691 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq543 OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq690 :); have qq692 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq479 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq460 _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq12 qq97 qq459 _ qq86))) qq541 qq691 :); have qq707 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq692 qq706 :);
        have qq708 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq532 qq707 :); have qq709 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq456 qq708 :); have qq710 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq314 qq709 :);
        have qq711 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq238 qq710 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq711 :)
      exact qqq0 (Classical.byContradiction qq712)); intro hpl)
  (suffices qqq0 : 2 * log (Nat.cast q.val) ≤ Nat.cast (ell u) → ParamV.X u * R * Nat.cast (ell u) + log (Nat.cast (finrank ℂ ↥(AV.sec X 1 (ell u)))) + adelicCost ↥K + (2 * log (Nat.cast p.val) + 2 * log (Nat.cast q.val)) ≤ limit u R from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let qq3 := log (Nat.cast q.val)
      let qq4 := log qq3
      let qq5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * qq3
      let qq6 := log qq5
      let qq7 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq6
      let qq8 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq4 + qq7
      let qq9 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467
        (log 1) + qq8
      let qq10 := log (ParamV.P u)
      have qq11 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 519900 qq10
      have qq12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq11
      have qq13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1) _ qq12
      have qq14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq13
      let qq15 := log (ParamV.P u ^ 300)
      let qq16 : ℝ := Nat.cast u.base.t
      let qq17 := qq16 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
      let qq18 := log qq17
      let qq19 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440000000000 qq18
      let qq20 := log qq16
      let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 qq20
      let qq22 := qq21 + OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      let qq23 : ℝ := Nat.cast (Param.r u.base)
      let qq24 := log qq23
      let qq25 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log qq24)
      let qq26 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log qq10) + qq25
      let qq27 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq16
      let qq28 := log qq27
      let qq29 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 qq28
      let qq30 := qq26 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 (log (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq29)
      let qq31 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq15 + qq19 + qq22 + qq30
      have qq32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq31 _ qq14
      let qq33 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10
      let qq34 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + qq33
      let qq35 := qq34 + qq9
      let qq36 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 519900 qq10)
      let qq37 := qq36 + qq9
      have qq38 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 300 (qq35 + qq31) (qq37 + qq31) qq10 qq32
      have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq30 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ qq22 qq15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ qq19 qq15
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 qq15)))
      have qq40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq35 _ qq39
      have qq41 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
      have qq42 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq38 qq40 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq41)
      let qq43 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq15 + qq19
      let qq44 := qq43 + qq22 + qq30
      have qq45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq44 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq34 qq9 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq33 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
      let qq46 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + qq33
      let qq47 := qq46 + qq9
      let qq48 := qq47 + qq44
      have qq49 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq48
        (qq35 + qq44) 1 qq45
      have qq50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have qq51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10) _ qq50
      have qq52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ qq51
      have qq53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq9 _ qq52
      have qq54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq44 _ qq53
      have qq55 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 1 qq48
        (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq10) + qq9 + qq44)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq54
      have qq56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq49 qq55 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
        (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      have qq57 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq42 qq56
      have qq58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 qq22 _ qq43 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ _ qq21 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 _)))
      have qq59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq47 _ qq58
      have qq60 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq54 qq59 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
      have qq61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 176912802562195907154608458403776293135974400
        (log 1)
      have qq62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq61
      have qq63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq8 _ qq62
      have qq64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq63
      let qq65 := qq21 + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      let qq66 := qq43 + qq65 + qq30
      have qq67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq66 _ qq64
      have qq68 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
      have qq69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 176912802562195907154608458403776293135974400 _) qq67 qq68
      have qq70 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq60 qq69
      have qq71 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq57 qq70
      have qq72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq30 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597440000000000 _ qq43 qq65 qq18
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597440000000000 _ qq19 _ qq18 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597440000000000 qq18)))
      let qq73 := qq46 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867
        (log 1) + qq8)
      have qq74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq72
      let qq75 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq15 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq18
      let qq76 := qq75 + qq65
      let qq77 := qq73 + (qq76 + qq30)
      have qq78 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 100000000 qq77 (qq73 + qq66) qq18 qq74
      have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 176912802562195907154608458403776293135974400 qq65 _ qq75 qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq21 _ _ qq20
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 qq20)))
      have qq80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq73 _ qq79
      let qq81 := qq75 + (OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 qq20 + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + qq30
      have qq82 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 1 qq77 (qq73 + qq81) qq20 qq80
      have qq83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq16
      have qq84 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq83
      have qq85 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 qq84
      have qq86 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq85
      have qq87 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq78 qq82 qq86
      have qq88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 qq6
      have qq89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq4) _ qq88
      have qq90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867
        (log 1)) _ qq89
      have qq91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq90
      have qq92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq91
      have qq93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 1733 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867 (log 1)) _ qq93
      have qq95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq4 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq6) _ qq94
      have qq96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq95
      have qq97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq96
      have qq98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 qq4
      have qq99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq6) _ qq98
      have qq100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407848133 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867
        (log 1)) _ qq99
      have qq101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq100
      have qq102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq101
      have qq103 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq97 qq102
      have qq104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
      have qq105 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq104
      have qq106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have qq107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
      have qq108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq106 qq107
      have qq109 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq108 qq104
      have qq117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867147067 176912802562195907154608458403776293135974400
        (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have qq118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq29 _ qq117
      have qq119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq26 _ qq118
      have qq120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ qq119
      let qq121 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq4 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq6
      let qq122 := qq46 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407848133 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867
        (log 1) + qq121)
      have qq123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq122 _ qq120
      have qq124 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq123 (@OAI.NumberTheory.HeckeWeil.Money.payRight 176912802562195907154608458403776293135974400 _ qq81 qq122 qq20 qq79)
      have qq125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 qq28
      have qq126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867147067 (log (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq125
      have qq127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq26 _ qq126
      have qq128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ qq127
      have qq129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq122 _ qq128
      have qq139 := fun (qq130 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq131 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq133 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq130 :);
        have qq134 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) qq131 :); have qq137 := (fun (qq132 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq135 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq134
        (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq132) :); have qq136 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq133 qq135 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq136 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq137 :)
      have qq140 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq139 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq141 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have qq142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have qq143 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have qq144 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have qq145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq144 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have qq146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq142 qq145
      have qq147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq146 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have qq148 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq141 qq147
      have qq149 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq148
      have qq150 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq149 qq83
      have qq151 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq150 (Param.t_big u.base)
      have qq152 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq151
      have qq153 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq140 qq152
      have qq154 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq153
      have qq155 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq154
      have qq156 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq124 qq129 qq155
      have qq157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1061476815373175442927650750422657758815848133 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000000255211775190703847597530955573826158592000000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867 (log 1)) _ qq157
      have qq159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq158
      have qq160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq46 _ qq159
      let qq161 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 qq28
      let qq162 := qq76 + (qq26 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867147067 (log (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq161))
      have qq163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq162 _ qq160
      let qq164 := OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815848133 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867
        (log 1) + qq121
      let qq165 := qq46 + qq164 + qq162
      have qq166 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 10000 qq165 (qq122 + qq162)
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq163
      have qq167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq162 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 qq46 _ qq164 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _ _ qq33 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _)))
      let qq168 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000353825605124391814309216916807552586271948800 1 + qq33
      let qq169 := qq168 + qq164
      have qq170 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 6932 qq165
        (qq169 + qq162) 1 qq167
      have qq171 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq166 qq170 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq172 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq156 qq171
      have qq175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867147067 (log (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have qq176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq161 _ qq175
      have qq177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq26 _ qq176
      have qq178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ qq177
      have qq179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq169 _ qq178
      have qq180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139095867 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867147067
        (log 1)
      have qq181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815848133 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq180
      have qq182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq181
      have qq183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq168 _ qq182
      have qq184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq76 + (qq26 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq161))) _ qq183
      have qq185 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq195 := fun (qq186 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq187 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq189 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq186 :);
        have qq190 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) qq187 :); have qq193 := (fun (qq188 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have qq191 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq190
        (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _))
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) qq188) :); have qq192 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq189 qq191 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq192 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq193 :)
      have qq196 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq195 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq197 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq185 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) qq140 qq196
      have qq198 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq179 qq184 qq197
      let qq199 := qq168 + (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815848133 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934
        (log 1) + qq121)
      have qq200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq125
      have qq201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq26 _ qq200
      have qq202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ qq201
      have qq203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq199 _ qq202
      let qq204 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq29
      have qq205 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 (log qq24)
      have qq206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log qq10)) _ qq205
      have qq207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq204 _ qq206
      have qq208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ qq207
      have qq209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq199 _ qq208
      have qq210 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq27
      have qq211 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq24
      let qq213 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq16)
      have qq217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq27
      have qq218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq213) _ qq217
      have qq219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq24) _ qq218
      have qq220 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq213
      have qq221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq220
      have qq222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq24) _ qq221
      have qq228 := fun (qq212 : qq213 = qq27) (qq214 : qq213 ≤ qq24) => have qq216 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq212 :); have qq223 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq219 qq222 qq216 :);
        have qq226 := (fun (qq215 : qq24 < qq27) => have qq224 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq213 qq24 qq222 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq24)) qq214) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq24 qq27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq24)) qq219 qq215) :); have qq225 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq223 qq224 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq225 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq226 :)
      have qq229 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq16 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq230 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have qq231 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq229 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq230)
      have qq232 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq16 qq230
      have qq233 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq23
      have qq234 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have qq235 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq234 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq16 qq16 qq106 qq83))
      have qq236 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq233 qq235
      have qq237 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq236 (Param.r_eq u.base)
      have qq238 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq237
      have qq239 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq232 qq238
      have qq240 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq228 qq231 qq239
      have qq241 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq210 _ _ _ qq211 qq153 qq240
      have qq242 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq203 qq209 qq241
      have qq243 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq198 qq242
      have qq244 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934 (log 1)) _ qq244
      have qq246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq121 _ qq245
      have qq247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq168 _ qq246
      let qq248 := qq26 + qq204
      let qq249 := qq76 + qq248
      have qq250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq249 _ qq247
      let qq251 := qq168 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934
        (log 1) + qq121)
      have qq252 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 6 (qq251 + qq249) (qq199 + qq249) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq250
      have qq253 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq252 qq209
      have qq254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq76 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq26 _ qq204 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ qq25 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
      have qq255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq254
      have qq256 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq10
      let qq258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq24
      have qq260 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq24
      have qq265 := fun (qq257 : 0 < qq258) => have qq263 := (fun (qq259 : qq24 ≤ 0) => have qq261 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq260 qq259 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq261 qq257 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq263 :)
      let qq267 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq258
      let qq268 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq24
      let qq273 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq24
      let qq274 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq27 + OAI.NumberTheory.HeckeWeil.Money.scale 100 qq213
      let qq275 := qq273 + qq267 + qq274
      have qq276 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq275 (qq268 + qq267 + qq274) qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ qq268 qq267 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq24)))
      have qq277 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq275 (qq273 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq258 + qq274) qq258 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq274 qq258
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq267 _ qq273 qq258 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq258)))
      have qq281 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq27
      have qq282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 qq213) _ qq281
      have qq283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq273 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq258) _ qq282
      have qq284 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq213
      have qq285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq284
      have qq286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (qq273 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq258) _ qq285
      have qq296 := fun (qq266 : qq267 = qq268) (qq269 : qq213 = qq27) (qq270 : qq213 ≤ qq24) (qq271 : 0 < qq27) => have qq278 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq266 :);
        have qq279 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq276 qq277 qq278 :); have qq280 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq269 :);
        have qq287 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq283 qq286 qq280 :); have qq288 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq279 qq287 :);
        have qq289 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq286 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq273 qq268 _ qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq24))) qq270 :); have qq294 := (fun (qq272 : qq258 ≤ 0) => have qq290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq274 qq258 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq267 _ qq268 qq258 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq258)))
        (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) qq272 :); have qq291 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq27 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq274 _ qq27 qq282) qq271) qq290 :); have qq292 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq289 qq291 :);
        have qq293 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq288 qq292 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq293 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq294 :)
      have qq297 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq24
      have qq298 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq296 qq297 qq231 qq239 qq153
      have qq299 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq265 qq298
      let qq301 := log (qq23 ^ 100)
      let qq307 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq10
      let qq308 := qq307 + qq273
      let qq309 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq301
      let qq310 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq213)
      let qq311 := qq307 + qq268
      let qq312 := qq311 + qq310
      have qq313 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq308 + qq310) qq312 qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq273 qq268 _ qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq24)))
      have qq314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq301
      have qq315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq213) _ qq314
      have qq316 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq27) _ qq315
      have qq317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq308 _ qq316
      have qq320 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 qq213
      have qq321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq301) _ qq320
      have qq322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq321
      have qq323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq308 _ qq322
      let qq329 := qq307 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq24
      have qq330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq315
      have qq331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq329 _ qq330
      have qq332 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq10
      have qq333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 qq24) _ qq332
      have qq334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq213)) _ qq333
      have qq336 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
        (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq24 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq213)))
      have qq337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq27
      have qq338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq213) _ qq337
      have qq339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 36 qq24) _ qq338
      have qq341 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 qq24
      have qq342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq307 _ qq341
      have qq343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq310 _ qq342
      have qq344 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (qq329 + qq310) qq312 qq24 qq343
      have qq351 := fun (qq300 : qq301 = qq268) (qq302 : qq213 = qq27) (qq303 : qq213 ≤ qq24) (qq304 : qq301 ≤ qq10) (qq305 : 0 < qq27) => have qq318 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq300 :);
        have qq319 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq313 qq317 qq318 :); have qq324 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq302 :); have qq325 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ qq308 qq27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ qq27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq27))) qq323 qq324 :);
        have qq326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq323 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq308 _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq273 _ qq307 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq24))) qq303 :); have qq327 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq325 qq326 :); have qq328 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq319 qq327 :);
        have qq335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq331 qq334 qq304 :); have qq340 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq336 qq339 qq305 :); have qq349 := (fun
        (qq306 : qq10 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 qq24) => have qq345 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq329 _ qq310 qq10 qq333) qq344 qq306 :);
        have qq346 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq340 qq345 :); have qq347 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq335 qq346 :); have qq348 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq328 qq347 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq348 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq349 :)
      have qq352 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq23 100
      have qq353 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq232 qq238
      have qq354 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 qq353
      have qq355 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have qq356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq23 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq355 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq23 qq23 _ _ qq233 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq23 99))
      have qq357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have qq358 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq356 qq357
      have qq359 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq358 (@And.left _ _ (@ParamV.P_bounds u))
      have qq360 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq354 qq359
      have qq361 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq351 qq352 qq231 qq239 qq360 qq153
      have qq362 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 qq24) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq24 _ qq211 6) _ _ _ qq256 qq299 qq361
      have qq363 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq253 qq255 qq362
      let qq364 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 (log qq10) + qq25 + qq204
      have qq365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq364 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 qq22 qq65 qq75 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ _ qq21 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 _)))
      have qq366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq365
      have qq367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq364 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998267 qq75 _ qq22 qq18
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ _ _ qq18 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597439999998267 qq18)))
      have qq368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq367
      have qq369 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq17
      let qq371 : ℝ := Nat.cast u.Y
      have qq374 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq371
      have qq375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq17 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ qq374
      have qq376 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq17
      have qq377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ qq376
      have qq378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq371) _ qq377
      have qq386 := fun (qq370 : qq371 ≤ qq17) (qq372 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ qq371) =>
        have qq379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq375 qq378 qq370 :); have qq381 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq375 qq372 :); have qq384 := (fun (qq373 : qq17 < rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have qq380 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq378
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq373 :);
        have qq382 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq380 qq381 :); have qq383 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq379 qq382 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq383 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq384 :)
      have qq387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq371
      have qq388 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
      have qq389 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 8) (Nat.cast 1 * (10 ^ 8)⁻¹) :))
      have qq390 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
      have qq391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
      have qq392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
      have qq393 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq391 qq392
      have qq394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
      have qq395 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
      have qq396 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq394 qq395
      have qq397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq393 qq396
      have qq398 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq390 qq397
      have qq399 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq398
      have qq400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
      have qq401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq399 qq400
      have qq402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq142 qq401
      have qq403 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
      have qq404 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq402 qq403
      have qq405 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq389 qq404
      have qq406 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq388 qq405
      have qq407 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq83 qq406
      have qq408 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq387 qq407
      have qq409 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq408 (ParamV.y_small u)
      have qq410 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq386 qq409 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ qq371 _ qq371 qq149 qq387) (@ParamV.y_big u))
      have qq411 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ qq369 (@exp_pos _) qq410
      have qq412 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq366 qq368 qq411
      have qq413 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq363 qq412
      have qq414 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq243 qq413
      have qq415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 qq15
      have qq416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 qq18) _ qq415
      have qq417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq22 _ qq416
      have qq418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq364 _ qq417
      have qq419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq418
      let qq420 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq15 + OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 qq18 + qq22
      let qq421 := qq420 + qq364
      have qq422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq4) _ qq88
      have qq423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934
        (log 1)) _ qq422
      have qq424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq168 _ qq423
      have qq425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq421 _ qq424
      have qq426 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u ^ 300 :)
      have qq427 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq5
      have qq428 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq354 qq359
      have qq429 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 qq428
      have qq434 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u ^ 300 :)
      have qq435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast (ell u))) _ qq434
      have qq436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq5) _ qq435
      have qq437 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ell u))
      have qq438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u ^ 300) :) _ qq437
      have qq439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq5) _ qq438
      have qq445 := fun (qq430 : (Nat.cast (ell u) = ParamV.P u ^ 300 :)) (qq431 : Nat.cast (ell u) < qq5) => have qq433 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq430 :);
        have qq440 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq436 qq439 qq433 :); have qq443 := (fun (qq432 : (qq5 ≤ ParamV.P u ^ 300 :)) => have qq441 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ qq5 qq439 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq5)) qq431) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq5 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq5)) qq436 qq432) :); have qq442 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq440 qq441 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq442 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq443 :)
      have qq446 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
      have qq447 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
      have qq448 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq357 qq447
      have qq449 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
      have qq450 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq448 qq449
      have qq451 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq446 qq450
      have qq452 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ qq104 qq451
      have qq453 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq452 (ell_eq u)
      have qq457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq420 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq26 _ qq204 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ qq25 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
      let qq458 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq4 + qq7
      let qq459 := OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404724933 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934
        (log 1) + qq458
      let qq460 := qq34 + qq459
      have qq461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq460 _ qq457
      have qq462 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 1
      have qq463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq33 _ qq462
      have qq464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq459 _ qq463
      have qq465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq421 _ qq464
      have qq466 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq461 qq465
      have qq467 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 22644838727961076115789882675683365521404723200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq468 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934 (log 1)) _ qq467
      have qq469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq458 _ qq468
      have qq470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq168 _ qq469
      have qq471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq421 _ qq470
      let qq472 := qq168 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006242934
        (log 1) + qq458) + qq421
      have qq473 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 128 qq472 (qq168 + qq459 + qq421) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq471
      have qq474 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq473
      have qq475 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq466 qq474
      let qq476 := qq420 + qq248
      have qq477 := OAI.NumberTheory.HeckeWeil.Money.payScale 519900 340282366920938463463374607431768211456 (qq460 + qq476) qq472 (log qq10 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq475
      let qq484 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq213)
      let qq485 := qq311 + qq484
      have qq486 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq308 + qq484) qq485 qq24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq308 qq311 _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq273 qq268 qq307 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq24)))
      have qq489 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 qq213
      have qq490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq301) _ qq489
      have qq491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq490
      have qq492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq308 _ qq491
      let qq498 := qq307 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq24
      have qq499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq213) _ qq314
      have qq500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27) _ qq499
      have qq501 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq498 _ qq500
      have qq502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 qq24) _ qq332
      have qq503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq213)) _ qq502
      have qq505 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
        (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq24 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq27 + (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq213)))
      have qq506 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq27
      have qq507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq309 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq213) _ qq506
      have qq508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 qq10 + OAI.NumberTheory.HeckeWeil.Money.scale 68 qq24) _ qq507
      have qq510 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 qq24
      have qq511 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq307 _ qq510
      have qq512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq484 _ qq511
      have qq513 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (qq498 + qq484) qq485 qq24 qq512
      have qq520 := fun (qq478 : qq301 = qq268) (qq479 : qq213 = qq27) (qq480 : qq213 ≤ qq24) (qq481 : qq301 ≤ qq10) (qq482 : 0 < qq27) => have qq487 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq478 :);
        have qq488 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq486 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq484 _ qq308 qq301 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq301
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq309 _ _ qq301 qq314))) qq487 :); have qq493 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq479 :); have qq494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ qq308 qq27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ qq27 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq27))) qq492 qq493 :);
        have qq495 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq492 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq308 _ _ qq24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 qq273 _ qq307 qq24
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq24))) qq480 :); have qq496 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq494 qq495 :); have qq497 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq488 qq496 :);
        have qq504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq501 qq503 qq481 :); have qq509 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq505 qq508 qq482 :); have qq518 := (fun
        (qq483 : qq10 < OAI.NumberTheory.HeckeWeil.Money.scale 32 qq24) => have qq514 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq498 _ qq484 qq10 qq502) qq513 qq483 :);
        have qq515 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq509 qq514 :); have qq516 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq504 qq515 :); have qq517 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq497 qq516 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq517 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq518 :)
      have qq521 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq520 qq352 qq231 qq239 qq360 qq153
      have qq522 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 qq24) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq24 _ qq211 5) _ _ _ qq256 qq299 qq521
      have qq523 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq256 128 qq522
      have qq524 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq477 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 qq460 _ qq476 qq10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 qq34 qq36 qq459 qq10 qq13)) qq523
      have qq526 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467
        (log 1)
      have qq527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404724933 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq526
      have qq528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq458 _ qq527
      have qq529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq36 _ qq528
      have qq530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq476 _ qq529
      have qq531 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 22644838727961076115789882675683365521404724933 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have qq532 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 (log 1)) _ qq531
      have qq533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq458 _ qq532
      have qq534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq36 _ qq533
      have qq535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq476 _ qq534
      let qq536 := qq36 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467
        (log 1) + qq458)
      have qq537 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 1
        (qq36 + (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404724933 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467
        (log 1) + qq458) + qq476) (qq536 + qq476) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq535
      have qq538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq420 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 qq204 _ qq26 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 _ _ qq29 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003121467 _)))
      have qq539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq536 _ qq538
      have qq540 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq537 qq539
      have qq541 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq185 1
      have qq547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
      have qq548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq547
      have qq554 := fun (qq542 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (qq543 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have qq545 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq542 :);
        have qq546 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) qq543 :); have qq552 := (fun (qq544 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
        have qq549 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) qq548 qq544 :); have qq550 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq546 qq549 :); have qq551 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq545 qq550 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq551 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq552 :)
      have qq555 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq554 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have qq556 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq541 OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq555
      have qq557 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq530 qq540 qq556
      have qq558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq420 + qq30) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 qq9 _ qq36 qq4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 qq8 qq458 _ qq4
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ qq7 qq4 qq98)))
      have qq559 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 1733 qq18
      have qq560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq15) _ qq559
      have qq561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq22 _ qq560
      have qq562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq30 _ qq561
      have qq563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq37 _ qq562
      have qq564 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq3
      have qq567 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 qq3
      have qq572 := fun (qq565 : 0 < qq5) => have qq570 := (fun (qq566 : qq3 ≤ 0) => have qq568 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq567 qq566 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq568 qq565 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq570 :)
      have qq577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq371 + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq17) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq3)
      have qq578 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq371
      have qq579 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq17) _ qq578
      have qq580 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq3) _ qq579
      have qq586 := fun (qq574 : qq3 ≤ qq371) (qq575 : qq371 ≤ qq17) => have qq581 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq577 qq580 qq574 :); have qq584 := (fun (qq576 : qq17 < qq3) =>
        have qq582 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq371 qq17 qq580 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq17 qq376)) qq575) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq17 qq3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq17
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq17 qq376)) qq577 qq576) :); have qq583 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq581 qq582 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq583 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq584 :)
      have qq587 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq586 hq qq409
      have qq594 := fun (qq1 : ¬2 * qq3 ≤ Nat.cast (ell u)) => have qq110 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq109 qq1 :); have qq111 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq110 :);
        have qq112 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq105 qq111 :); have qq113 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq112 :); have qq114 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq113 :);
        have qq115 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 qq103 qq114 :); have qq116 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq87 qq115 :);
        have qq173 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq116 qq172 :); have qq174 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq71 qq173 :);
        have qq454 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq445 qq453 qq111 :); have qq455 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq426 _ _ _ qq427 qq429 qq454 :);
        have qq456 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq419 qq425 qq455 :); have qq525 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq456 qq524 :);
        have qq573 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq572 qq112 :); have qq588 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq564 _ _ _ qq369 qq573 qq587 :);
        have qq589 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq558 qq563 qq588 :); have qq590 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq557 qq589 :);
        have qq591 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq525 qq590 :); have qq592 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq414 qq591 :); have qq593 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq174 qq592 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq593 :)
      exact qqq0 (Classical.byContradiction qq594)); intro hql)
  unfold limit
  linarith only [hdim, hk, hcost, hpl, hql]

variable {m : ℕ} {ι : Type} {z : Pad p → ι → X}

theorem global_tuple [MetricKit] [X.Algebraic]
    (hd : X.Defined K)
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R)
    (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    (hpq : p ≠ q)
    {a : Pad p → Fin X.g → X → ℂ}
    (ha : ∀ e i, X.Target 1 (ell u) X.act K e (a e i))
    {b : Pad q → Fin X.g → X → ℂ}
    (hb : ∀ e i, X.Target 1 (ell u) X.act K e (b e i)) :
    ∃ f : Fin X.g → X → ℂ, (∀ i, X.SmallSec 1 (ell u) X.act K (limit u R) (f i)) ∧
      (∀ e, IsRep K e → ∀ i x,
        X.fee 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹) ∧
      (∀ e, IsRep K e → ∀ i x j, X.chord (.fin e) x (z e j) ≤ (p.val : ℝ)⁻¹ →
        X.fee 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹ ^ (m * X.e + 1)) ∧
      (∀ e, IsRep K e → ∀ i x,
        X.fee 1 (ell u) (.fin e) (f i - b e i) x ≤ (q.val : ℝ)⁻¹ ^ 2) := by
  have sm : ∀ f ∈ family u K m z R, X.SmallSec 1 (ell u) X.act K (u.X * R * ell u) f :=
    fun _ h => h.1
  choose f hf ha' hb' using fun i =>
    AV.round_pair (fun _ hg _ _ h => (hd hg).meter_transport h _ _) _ hs sm hpq
      (fun e => a e i) (fun e => b e i) (fun e => ha e i) (fun e => hb e i)
  (suffices qqq0 : HPow.hPow (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹ (OfNat.ofNat (nat_lit 2)) ≤ (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹ → ∃ (f : Fin (AV.g X) → X.pts → ℂ), (∀ (i : Fin
     (AV.g X)), AV.SmallSec X (OfNat.ofNat (nat_lit 1)) (ell u) (PV.act X.toPV) K (limit u R) (f i)) ∧ (∀ (e : Pad p), IsRep K e → ∀ (i : Fin (AV.g X)) (x : X.pts), AV.fee X (OfNat.ofNat (nat_lit 1)) (ell u) (EC.World.fin e)
     (f i - a e i) x ≤ (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹) ∧ (∀ (e : Pad p), IsRep K e → ∀ (i : Fin (AV.g X)) (x : X.pts) (j : ι), PV.chord X.toPV (EC.World.fin e) x (z e j) ≤ (Nat.cast (p.val (p := fun (p : ℕ) =>
     Nat.Prime p)))⁻¹ → AV.fee X (OfNat.ofNat (nat_lit 1)) (ell u) (EC.World.fin e) (f i - a e i) x ≤ HPow.hPow (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹ (m * AV.e X + OfNat.ofNat
     (nat_lit 1))) ∧ ∀ (e : Pad q), IsRep K e → ∀ (i : Fin (AV.g X)) (x : X.pts), AV.fee X (OfNat.ofNat (nat_lit 1)) (ell u) (EC.World.fin e) (f i - b e i) x ≤ HPow.hPow (α := ℝ) (Nat.cast (q.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹
     (OfNat.ofNat (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq2 : ℝ := Nat.cast p.val
      let qq3 := qq2⁻¹
      let qq4 := log qq3
      have qq5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log qq2)
      have qq6 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (qq3 ^ 2)) :) _ qq5
      have qq7 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq4) _ qq6
      have qq8 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq7
      have qq9 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv qq2)
      have qq10 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq8 qq9
      let qq11 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log qq2) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (qq3 ^ 2))
      have qq12 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq4 + qq11) (OAI.NumberTheory.HeckeWeil.Money.scale 1
        (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3 qq4 + qq11) qq4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ qq4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ qq4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 qq4)))
      have qq13 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq3 2)
      have qq14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) qq12 qq13
      have qq15 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq10 qq14
      have qq16 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
      have qq17 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3 qq4 + qq11)
      have qq18 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
      have qq19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 qq4) _ qq18
      have qq20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq19
      have qq21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq17 qq20 qq16
      have qq22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have qq23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq2
      have qq24 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ qq22 qq23
      have qq25 := Nat.Prime.one_le (@Subtype.prop ℕ (fun p => Nat.Prime p) p)
      have qq26 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq24 qq25
      have qq27 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq26
      have qq28 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq11 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ qq5)) qq27
      have qq29 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq26
      have qq30 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame qq2) qq29
      have qq31 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN qq3 2
      have qq32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq31 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq3 qq3 _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq3 1))
      have qq33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq3
      have qq34 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq32 qq33
      have qq38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 qq4)
      have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log qq2) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (qq3 ^ 2)) :) _ qq38
      have qq40 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (qq3 ^ 2) :)
      have qq41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log qq2)) _ qq40
      have qq42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq4) _ qq41
      have qq47 := fun (qq1 : (¬qq3 ^ 2 ≤ qq3 :)) => have qq35 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq34 qq1 :); have qq36 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq35 :);
        have qq37 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ qq30 qq36 :); have qq43 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq39 qq42 qq37 :);
        have qq44 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq28 qq43 :); have qq45 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq21 qq44 :); have qq46 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq15 qq45 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ qq46 :)
      exact qqq0 (Classical.byContradiction qq47)); intro hp2)
  refine ⟨f, fun i => (hf i).mono (round_bound hi hp hq hk hr),
    fun e he i x => ((ha' i e he).uniform sm x).trans hp2, ?_,
    fun e he i x => (hb' i e he).uniform sm x⟩
  intro e he i x j hx
  rw [pow_succ']
  refine le_trans (ha' i e he x (r := (p.val : ℝ)⁻¹ ^ (m * X.e)) (by positivity)
    (fun _ hg => hg.2 e j x hx)) ?_
  exact mul_le_mul_of_nonneg_right hp2 (by positivity)

lemma to_report {F : Amb} [NumberField F] (d : X.Defined F)
    (hle : F ≤ K) {C : ℝ} (hc : Volume.Bound X C)
    (hr : 1 ≤ R) (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    {f : Fin X.g → X → ℂ}
    (hf : ∀ i, X.SmallSec 1 (ell u) X.act K (limit u R) (f i))
    (tr : X.Transverse (ell u) f) : Report d K u C R f := by
  refine hc.plain d hle (ell_pos u) (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : ℝ := Nat.cast (Param.r u.base)
                                         let q3 := log q2
                                         let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 300010000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q5 : ℝ := Nat.cast u.base.t
                                         let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 300010000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1)
                                         let q7 := q4 + q6
                                         let q8 := Nat.cast (ell u) * (R * q2)
                                         let q9 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q8
                                         let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 q9
                                         let q11 := log (ParamV.P u)
                                         let q12 := q10 + OAI.NumberTheory.HeckeWeil.Money.scale 3000000 q11
                                         have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 q8
                                         have q14 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q13
                                         have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q14
                                         have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q15
                                         let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (R * q2))
                                         let q18 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log R)
                                         let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q8)
                                         let q20 := q18 + (q19 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast (ell u))))
                                         let q21 := log q9
                                         let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q21
                                         let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 300010000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                         let q24 := q22 + q23
                                         let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 3000000 (log (q2 ^ 100))
                                         let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (ParamV.P u ^ 300)) + q25
                                         let q27 := q20 + (q24 + q26)
                                         have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q16
                                         let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                                         let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q29
                                         let q31 := q30 + q12
                                         let q32 := q31 + q7 + q27
                                         let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 q8
                                         let q34 := q33 + q12
                                         have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 q32 (q34 + q7 + q27) q8 q28
                                         have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 6931 q12 _ q30 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q10 _ _ q9
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 6931 q9)))
                                         have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q36
                                         let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 13862 q9
                                         let q39 := q30 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 3000000 q11) + q7 + q27
                                         have q40 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 1 q32 q39 q9 q37
                                         have q41 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q40 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q8))
                                         have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 _ _ q30 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 _ _ q38 q11
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3000000 q11)))
                                         have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q42
                                         let q44 := q30 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11)
                                         let q45 := q44 + q7
                                         have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 300 (q45 + q27) q39 q11 q43
                                         have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q26 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q25 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
                                         have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q47
                                         have q49 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                                         have q50 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q48 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q49)
                                         have q51 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q41 q50
                                         have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300000000 _ q4 q6 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300000000 _ _ _ q3
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 300000000 q3)))
                                         let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (ParamV.P u ^ 300)) + q25
                                         let q54 := q20 + (q24 + q53)
                                         have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q54 _ q52
                                         let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q57 := q44 + (q56 + q6)
                                         have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 3000000 100 (q57 + q54) (q45 + q54) q3 q55
                                         have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 q53 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 q25 _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3000000 3000000 _)))
                                         have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q59
                                         have q61 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 100
                                         have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q60 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q61)
                                         have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 300010000 _ q6 q56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300010000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 300010000 _)))
                                         let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (ParamV.P u ^ 300)) + OAI.NumberTheory.HeckeWeil.Money.scale 6000000 (log (q2 ^ 100))
                                         have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q20 + (q24 + q64)) _ q63
                                         have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300010000 q24 _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 300010000 q23 _ q22 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 300010000 300010000 _)))
                                         let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q5)
                                         let q68 := q67 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log 1)
                                         have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q44 + (q56 + q68)) _ q66
                                         have q70 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0)))
                                         have q71 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q69 q70
                                         have q72 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q71
                                         have q73 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q51 q72
                                         let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 600020000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q5))
                                         let q75 := q22 + q74 + q64
                                         have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log R)
                                         have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q76
                                         have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q19 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast (ell u)))) _ q77
                                         have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q78
                                         let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q81 := q80 + q68
                                         let q82 := q44 + q81
                                         have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q79
                                         have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q3
                                         have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
                                         have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q85
                                         have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q86
                                         have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q20 + q75) _ q87
                                         have q89 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q83 q88
                                         have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (R * q2))
                                         have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R)) _ q90
                                         have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q19 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast (ell u)))) _ q91
                                         have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q92
                                         have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q93
                                         have q95 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
                                         have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                         have q97 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q5 q96
                                         have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                         have q99 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q98 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q5 q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)))
                                         have q100 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q99
                                         have q101 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q100 (Param.r_eq u.base)
                                         have q102 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q97 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q101)
                                         have q103 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q95 q102
                                         have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q103
                                         have q105 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q94 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104)
                                         have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log (Nat.cast (ell u)))
                                         have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q106
                                         have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q17 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R)) _ q107
                                         have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q108
                                         have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q109
                                         have q111 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q110 q94
                                         have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log q8)
                                         have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast (ell u)))) _ q112
                                         have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q17 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R)) _ q113
                                         have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q114
                                         have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q115
                                         have q117 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q102
                                         have q118 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                         have q119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q118 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 99))
                                         have q120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                         have q121 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q119 q120
                                         have q122 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q121 (@And.left _ _ (@ParamV.P_bounds u))
                                         have q123 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q117 q122
                                         have q124 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q123
                                         have q125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                                         have q126 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                         have q127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                         have q128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q120 q127
                                         have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                         have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q128 q129
                                         have q131 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q126 q130
                                         have q132 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q125 q131
                                         have q133 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q132 (ell_eq u)
                                         have q134 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q124 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q133)
                                         have q135 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q134 q103
                                         have q136 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q135
                                         have q137 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q111 q116 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q136)
                                         have q138 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q105 q137
                                         have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q80 q68 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _)))
                                         let q140 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (Nat.cast (ell u)))
                                         let q141 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R) + q140
                                         have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q141 + q75) _ q139
                                         have q143 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q116
                                         have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q64 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q22 _ q74 q21
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q21)))
                                         let q145 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q68
                                         have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q44 + q145) _ q144
                                         have q147 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q8
                                         have q148 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q147 q135
                                         have q149 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q148
                                         have q150 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q146 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149)
                                         have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 6931 q9
                                         have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q151
                                         have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ q152
                                         have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q145 _ q153
                                         let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q21
                                         let q156 := q155 + q74 + q64
                                         let q157 := q141 + q156
                                         have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q154
                                         have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 6931 1
                                         have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q159
                                         have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q160
                                         have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q145 _ q161
                                         have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q162
                                         have q164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                         have q165 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q164 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                         have q166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q165 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
                                         have q167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q166 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q2 R)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 R)))
                                         have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q167 q125
                                         have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q168 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)))
                                         have q170 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (limit u R) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q169
                                         let q177 := q30 + (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11)
                                         have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q80 q68 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _)))
                                         have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q178
                                         have q180 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 (q177 + q145 + q157) (q177 + q81 + q157) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q179
                                         have q181 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _ q163) q180 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                         have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q68 q80 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q67 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _)))
                                         have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q182
                                         have q184 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
                                         have q185 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q183 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q157 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q141 _ q156 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q18 q140 _ q77))) q184
                                         have q186 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q181 q185
                                         let q187 := q18 + q140
                                         have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300010000 _ _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 300010000 q23 q74 q155 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 300010000 300010000 _)))
                                         let q189 := q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)
                                         let q190 := q177 + (q80 + q189)
                                         have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q190 _ q188
                                         have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 300010000 q3
                                         have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q192
                                         have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q189 _ q193
                                         have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q194
                                         let q196 := q155 + q23
                                         have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q187 + (q196 + q64)) _ q195
                                         have q198 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q97 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q101)
                                         have q199 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q197 q198
                                         have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3000000 3000000 (log (q2 ^ 100) :)
                                         have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (ParamV.P u ^ 300)) :) _ q200
                                         have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q201
                                         have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q202
                                         let q204 := q4 + q189
                                         have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q177 + q204) _ q203
                                         have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 _ q12 q30 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3000000 _ _ q10 q11
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3000000 q11)))
                                         have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q187 + (q196 + q53)) _ q206
                                         have q208 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q117 q122
                                         have q209 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q205 q207 q208
                                         have q210 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q199 q209
                                         have q211 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q186 q210
                                         have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (ParamV.P u ^ 300) :)
                                         have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q212
                                         have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q196 _ q213
                                         have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q214
                                         let q216 := q31 + q204
                                         have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q215
                                         have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q124 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q133)
                                         have q219 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q217 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q187 q20 _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q140 _ q18 _ q107))) q218
                                         have q220 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q219 (@OAI.NumberTheory.HeckeWeil.Money.payLt 13861 _ _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payZero 13862 _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q216 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q31 q34 q204 q8 q15)) q135)
                                         have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q21
                                         have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q221
                                         have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q222
                                         have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q223
                                         have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q34 + q204) _ q224
                                         have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log 1)
                                         have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q226
                                         have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q227
                                         have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q228
                                         have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q229
                                         have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 300010000 q68 q6 q4 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300010000 q67 _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 300010000 _)))
                                         have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q233
                                         let q240 := q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                         let q241 := q30 + q240
                                         have q242 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 q241 (q33 + q240) q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q30 q33 _ q8 q14)
                                         have q243 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 1 q241 (q30 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q9
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6931 q240 _ q30 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q10 q38 _ q9 q151))
                                         have q246 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q241 (q30 + (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q240 _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q10 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
                                         have q254 := fun (q235 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q9 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q8) (q236 : q9 < 1)
                                           (q237 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q238 : 0 < q8) =>
                                           have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q243 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q235) :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q244
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLt 6930 _ q241 _ q9 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 6931 q240 _ q30 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q10 q38 _ q9 q151))
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q30 _ q240 _ q160) q236) :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q241 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q30 _ q240 _ q160)) q246 q237 :); have q252 := (fun (q239 : log
                                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q248 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q240 _ q33 _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q10 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q239 :);
                                           have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 13861 _ _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payZero 13862 _)
                                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q30 q33 _ q8 q14) q238) q248 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q247 q249 :);
                                           have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q245 q250 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q251 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q252 :)
                                         have q255 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q8
                                         have q257 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                         have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                         have q259 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                         have q260 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                         have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q260 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                         have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q258 q261
                                         have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q262 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                         have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q257 q263
                                         have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q264
                                         have q266 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q265 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
                                         have q267 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q266 (Param.t_big u.base)
                                         have q268 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q267
                                         have q275 := fun (q1 : ¬1 ≤ limit u R) => have q171 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q170 q1 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q171 :);
                                           have q173 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q158 q163 q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q150 q173 :);
                                           have q175 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q138 q174 :); have q176 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q73 q175 :);
                                           have q231 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q148 q172 :); have q232 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q225 q230 q231 :);
                                           have q256 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q254 q255 q172 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q135 :);
                                           have q269 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q256 q268 :); have q270 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 300010000 _) q234 q269 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q232 q270 :);
                                           have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q220 q271 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q211 q272 :);
                                           have q274 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q176 q273 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q274 :)
                                         exact Classical.byContradiction q275)) (hs.trans ?_) hf tr
  exact Submodule.span_mono fun _ h => h.1.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : ℝ := Nat.cast (ell u)
                                                     let q3 : ℝ := Nat.cast (Param.r u.base)
                                                     let q4 := q2 * (R * q3)
                                                     let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                                                     let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q4
                                                     let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
                                                     let q8 := q5 + q7
                                                     have q9 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q8 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + q7) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _
                                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _))
                                                     have q10 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q8 (q5 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q6) q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 _ q5 q6
                                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6))
                                                     have q11 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q4
                                                     have q12 := OAI.NumberTheory.HeckeWeil.Money.flipEq q7 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4) q11
                                                     have q13 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q10 q12
                                                     have q14 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                     have q15 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q14 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                                     have q16 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q15 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
                                                     have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q3 R)
                                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 R)))
                                                     have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                     have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q2)
                                                       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q2)))
                                                     have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 R
                                                     have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q20 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                     have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (R * q3) q2
                                                     have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
                                                     have q24 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le (ParamV.X u * R * q2) (limit u R) _ _ q23 q19
                                                     have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                     have q29 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                                     have q30 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q29 hr
                                                     have q31 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                                     have q32 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q30 q31
                                                     have q33 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q28 q32
                                                     have q34 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + q7)
                                                     have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) (OAI.NumberTheory.HeckeWeil.Money.scale 2 q4) q7 q4
                                                       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                                                     have q36 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q35 q33
                                                     have q39 := fun (q1 : ¬ParamV.X u * R * q2 ≤ limit u R) => have q25 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q24 q1 :);
                                                       have q26 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q25 :); have q27 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 _ q5 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q5 _ q7 q4
                                                       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)) q26 :); have q37 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q27 q36 :);
                                                       have q38 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q13 q37 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q38 :)
                                                     exact Classical.byContradiction q39))

end SAV.Approx
