-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Heat
public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit
public import OAI.NumberTheory.EllipticRank.Inv.Game.Excess
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Resets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Book

/-- Rebate probe (not coupon ask). -/
def Job.ask (v) (j : B.Job true) : B.Gen v :=
  ⟨_,B.trade_atom j.tx.property v⟩

namespace Play

variable (r : B.Play)

/-- Rebate probes to heat along. -/
def row (v) := (r.job true).map (Job.ask v)

/-- Row price sum. -/
def quoteRow (p : P.Table) (v) := (r.row v).total (fun i => p.cost v i.val)

/-- Fast-job payoff total. -/
def fast (p : P.Table) := (r.job true).total (fun j => j.trade.payoff p)

theorem fast_eq (p : P.Table) :
    r.fast p = ∑ v, P.K.wt v * (r.quoteRow p none - r.quoteRow p (some v)) := by
  simp only [quoteRow,row,SlotList.total_map]
  simp only [SlotList.total,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases (r.job true).slot i; rfl

end Play
end Book

namespace Seal

/-- Target rebate per basket, at reference inputs. Together with predicted cash
it covers deficit cost and frozen reset charges with a definite margin. -/
def target (s : Seal W B) (r : B.Play) (x : State W) :=
  r.burden + (r.bulk / (P.s.G : ℝ)^2) / 2 + P.s.L * s.resets r - s.proceeds r x

variable {s : Seal W B} {r : B.Play} {x y : State W}

theorem Near.target_anti (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.target r y ≤ s.target r x :=
  sub_le_sub le_rfl (n.proceeds_mono g r)

/-- Threat, with burden as debt, forces quoted rebates to meet target with margin. -/
theorem Aligned.target {p} (e : s.Aligned x p) (n : s.Near x)
    (q : B.Quoted E p) (t : r.Threat E) :
    s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p := by
  obtain ⟨h,c,g⟩ := r.priced
  have w := t p h q c
  rw [g,Book.Play.earnings,r.breakdown] at w
  unfold Seal.target Book.Play.fast
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Book.Basket.bulk r.toBasket
   let qq3 : ℝ := Nat.cast P.s.G
   let qq4 := qq3 ^ 2
   let qq5 := qq2 / qq4
   have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq7 := P.s.L
   let qq8 : ℝ := Nat.cast (Scale.T P.s)
   let qq9 := qq8⁻¹
   let qq10 := SlotList.total (r.job true) fun j => Trade.payoff p (Book.Job.trade j)
   let qq11 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq11) qq12
   have qq14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq2) qq13 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq15 := @RankCircuits.Cash.Proof.certify _ qq11 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq14 (@Book.Play.bulk_one P B r)
   have qq16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have qq17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16
   have qq18 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have qq19 := Grains.Proof.lower _ _ _ qq18 (@Grains.Proof.head _ qq7 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ qq7 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ qq7 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq22 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq21)
   have qq23 := Grains.Proof.lower _ _ _ qq22 (@Grains.Proof.head _ qq8 1000000 _ (@Grains.Proof.tail qq3 _ 64 _ qq21))
   have qq24 := Grains.Proof.pre_pos _ 200 _ qq23 Grains.Proof.eps_pos
   let qq25 := RankCircuits.Cash.Proof.pre qq8 200 RankCircuits.Cash.Proof.eps
   have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq25) rfl
   let qq27 := RankCircuits.Cash.Proof.pre qq2 1 RankCircuits.Cash.Proof.eps
   have qq28 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq27)
   have qq29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq28 rfl
   let qq30 := RankCircuits.Cash.Proof.pre qq8 200 qq27
   have qq31 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq25) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq30)
   have qq32 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq26 qq29 qq31
   have qq33 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq15 (Grains.Proof.pos (⟨1, 0, 1⟩) _ qq24 rfl) qq32
   have qq34 := @RankCircuits.Cash.Proof.normAtom ℝ qq11 (Book.Play.burden r)
   let qq35 := RankCircuits.Cash.Proof.pre qq4⁻¹ 1 RankCircuits.Cash.Proof.eps
   have qq36 := RankCircuits.Cash.Proof.preL qq2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq35)
   have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq36 (@Eq.refl Bool true)
   have qq38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 (qq4⁻¹)) qq37
   have qq39 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq11 qq2 qq4) qq38
   have qq40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq34 qq39 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq41 := RankCircuits.Cash.Proof.pre (Book.Play.burden r) 1 RankCircuits.Cash.Proof.eps
   have qq42 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq43 := @RankCircuits.Cash.Proof.azl ℝ qq11 RankCircuits.Cash.Proof.z
   let qq44 := RankCircuits.Cash.Proof.pre qq2 1 qq35
   have qq45 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq46 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq42 qq45 qq43
   let qq47 := SlotList.total (r.job false) fun j => Trade.payoff p (Book.Job.trade j)
   let qq48 := RankCircuits.Cash.Proof.pre qq47 1 RankCircuits.Cash.Proof.eps
   let qq49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
   let qq50 := RankCircuits.Cash.Proof.pre qq10 1 RankCircuits.Cash.Proof.eps
   let qq51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
   have qq52 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq47) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq10) (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq49 qq51)
   let qq53 := SlotList.total r.sale fun s => Trade.payoff p (Book.Sale.trade s)
   let qq54 := RankCircuits.Cash.Proof.pre qq53 1 RankCircuits.Cash.Proof.eps
   let qq55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq54
   let qq56 := RankCircuits.Cash.Proof.node qq49 qq55
   have qq57 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq11 qq49 qq55) (@RankCircuits.Cash.Proof.aj ℝ qq11 qq51 qq56)
   have qq58 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq52 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq53) qq57
   let qq59 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq44)
   have qq60 := @RankCircuits.Cash.Proof.aj ℝ qq11 qq51 (RankCircuits.Cash.Proof.node qq59 qq56)
   have qq61 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq56 qq59) qq60
   have qq62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq58 (RankCircuits.Cash.Proof.normNeg _ _ _ qq40 qq46) qq61
   have qq63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq62 w
   have qq64 := Grains.Proof.pre_pos _ 2 _ (Grains.Proof.lower _ _ _ qq19 qq20) Grains.Proof.eps_pos
   have qq65 := RankCircuits.Cash.Proof.preR qq3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq41)
   have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq65 rfl
   have qq67 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq44 RankCircuits.Cash.Proof.eps qq44 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq44)
   have qq68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq67 (@Eq.refl Bool true)
   let qq69 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq41)
   let qq70 := RankCircuits.Cash.Proof.pre qq3 2 qq44
   let qq71 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq70
   have qq72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq66 qq68 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq69 qq71)
   have qq73 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq48 RankCircuits.Cash.Proof.eps qq48 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq48)
   have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq73 (@Eq.refl Bool true)
   have qq75 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq54 RankCircuits.Cash.Proof.eps qq54 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq54)
   have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 (@Eq.refl Bool true)
   let qq77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq48)
   let qq78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq54)
   have qq79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq74 qq76 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq77 qq78)
   have qq80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq72 qq79 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq81 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq50 RankCircuits.Cash.Proof.eps qq50 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq50)
   have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq81 (@Eq.refl Bool true)
   let qq83 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq50)
   let qq84 := RankCircuits.Cash.Proof.node qq78 qq77
   have qq85 := @RankCircuits.Cash.Proof.aj ℝ qq11 qq83 (RankCircuits.Cash.Proof.node qq84 (RankCircuits.Cash.Proof.node qq71 qq69))
   have qq86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq82 qq80 qq85
   have qq87 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq63 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq64 rfl) qq86
   have qq88 := @RankCircuits.Cash.Proof.epsL ℝ qq11 RankCircuits.Cash.Proof.eps
   have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq3 _ _ _ 1 1 qq88) rfl
   have qq90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq3)) qq89
   have qq91 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq35)
   have qq92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq91 rfl
   have qq93 := @RankCircuits.Cash.Proof.ajs ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq35)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq94 := Grains.Proof.invert _ _ _ _ _ qq90 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 (qq4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq64 rfl) qq92 qq93
   have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq27) rfl
   have qq96 := @RankCircuits.Cash.Proof.preR ℝ _ qq2 qq35 RankCircuits.Cash.Proof.eps qq35 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq35)
   have qq97 := @RankCircuits.Cash.Proof.preL ℝ _ qq3 qq35 qq27 qq44 2 qq96
   have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq97 (@Eq.refl Bool true)
   have qq99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq95 qq98 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq100 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq27
   have qq101 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq102 := @RankCircuits.Cash.Proof.left0 ℝ _ qq71 qq69 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq70) RankCircuits.Cash.Proof.z qq69 qq101 (@RankCircuits.Cash.Proof.azl ℝ qq11 qq69)
   have qq103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq102 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq84 qq69)
   have qq104 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq83 qq100) (RankCircuits.Cash.Proof.node qq84 qq69)
   have qq105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq11 qq83 qq100) qq103 qq104
   have qq106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq87 (RankCircuits.Cash.Proof.heqMul _ _ _ qq94 qq99) qq105
   have qq107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq28 rfl
   have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq50 qq25 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ qq8 qq50 _ qq50 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq50))) rfl
   let qq109 := RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 200 qq50)
   let qq110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq109
   let qq111 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
   have qq112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq108 qq107 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq110 qq111)
   have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq54 qq25 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ qq8 qq54 _ qq54 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq54))) rfl
   have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq48 qq25 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ qq8 qq48 _ qq48 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq48))) rfl
   let qq115 := RankCircuits.Cash.Proof.pre qq8 200 qq54
   let qq116 := RankCircuits.Cash.Proof.pre qq3 2 qq115
   let qq117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq116
   let qq118 := RankCircuits.Cash.Proof.pre qq8 200 qq48
   let qq119 := RankCircuits.Cash.Proof.pre qq3 2 qq118
   let qq120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq119
   have qq121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq113 qq114 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq117 qq120)
   have qq122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq41 qq25 _ 2 (@RankCircuits.Cash.Proof.preR ℝ _ qq8 qq41 _ qq41 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq41))) rfl
   let qq123 := RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 200 qq41)
   let qq124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq123
   have qq125 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq120 qq117) qq124
   have qq126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq121 qq122 qq125
   have qq127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq112 qq126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq128 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq106 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq24 rfl) qq127
   have qq129 := @RankCircuits.Cash.Proof.normAtom ℝ qq11 (Seal.proceeds s r x)
   let qq130 := qq8 ^ 200
   have qq131 := @RankCircuits.Cash.Proof.normAtom ℝ qq11 (qq130⁻¹)
   let qq132 := RankCircuits.Cash.Proof.pre qq130⁻¹ 1 RankCircuits.Cash.Proof.eps
   have qq133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq132) (@Eq.refl Bool true)
   have qq134 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq11) qq131 qq133
   have qq135 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq11 1 qq130) qq134
   have qq136 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq129 qq135 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq137 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq138 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq53 qq55 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq54) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq53) qq137
   let qq139 := RankCircuits.Cash.Proof.pre (Seal.proceeds s r x) 1 RankCircuits.Cash.Proof.eps
   let qq140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq132
   have qq141 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq139) qq140) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq54)
   have qq142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq136 qq138 qq141
   have qq143 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq142 (proceeds e n r)
   have qq144 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq139)
   have qq145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq144 rfl
   have qq146 := @RankCircuits.Cash.Proof.preR ℝ _ qq8 qq132 RankCircuits.Cash.Proof.eps qq132 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq132)
   have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq146 (@Eq.refl Bool true)
   let qq148 := RankCircuits.Cash.Proof.pre qq8 200 qq139
   let qq149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq148
   let qq150 := RankCircuits.Cash.Proof.pre qq8 200 qq132
   let qq151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq150
   have qq152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq145 qq147 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq149 qq151)
   have qq153 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq54)
   have qq154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq153 rfl
   have qq155 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq149 qq151) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq115)
   have qq156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq152 qq154 qq155
   have qq157 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq143 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq24 rfl) qq156
   have qq158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq8 _ _ _ 2 1 qq88) rfl
   have qq159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq8 _ _ _ 1 1 qq88) rfl
   have qq160 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ qq8 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq8)) qq159
   have qq161 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq160 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq8) qq158
   have qq162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq8 _ _ _ 3 3 qq88) rfl
   have qq163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq161 qq162
   have qq164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq8 _ _ _ 6 6 qq88) rfl
   have qq165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq163 qq164
   have qq166 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 12 12 qq88
   have qq167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq166 rfl
   have qq168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq165 qq167
   have qq169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB qq8 _ _ _ 24 1 qq88) rfl
   have qq170 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq168 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq8) qq169
   have qq171 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 25 25 qq88
   have qq172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq171 rfl
   have qq173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq170 qq172
   have qq174 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 50 50 qq88
   have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq174 rfl
   have qq176 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq173 qq175
   have qq177 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 100 100 qq88
   have qq178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq177 rfl
   have qq179 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq176 qq178
   have qq180 := RankCircuits.Cash.Proof.preL qq8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq132)
   have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
   have qq182 := @RankCircuits.Cash.Proof.ajs ℝ qq11 qq151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   let qq183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq25
   have qq184 := Grains.Proof.invert qq130 qq183 qq140 qq151 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq151) qq179 qq131 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq24 rfl) qq181 qq182
   have qq185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq88 rfl
   have qq186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq150) (@Eq.refl Bool true)
   have qq187 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq150)
   have qq188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq185 qq186 qq187
   have qq189 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq157 (RankCircuits.Cash.Proof.heqMul _ _ _ qq184 qq188) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ qq149 qq151 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq149 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq150 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq190 := RankCircuits.Cash.Proof.pre qq3 2 RankCircuits.Cash.Proof.eps
   have qq191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq190) rfl
   have qq192 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq148 RankCircuits.Cash.Proof.eps qq148 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq148)
   have qq193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq192 (@Eq.refl Bool true)
   let qq194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq190
   let qq195 := RankCircuits.Cash.Proof.pre qq3 2 qq148
   let qq196 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq195
   have qq197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq191 qq193 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq194 qq196)
   have qq198 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq115 RankCircuits.Cash.Proof.eps qq115 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq115)
   have qq199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq198 (@Eq.refl Bool true)
   have qq200 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq196 qq194) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq116)
   have qq201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq197 qq199 qq200
   have qq202 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq189 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq64 rfl) qq201
   let qq203 := RankCircuits.Cash.Proof.node qq194 qq111
   have qq204 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq111 qq194) (@RankCircuits.Cash.Proof.aj ℝ qq11 qq196 qq203)
   let qq205 := RankCircuits.Cash.Proof.node qq196 qq203
   have qq206 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq204 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq110 qq205)
   have qq207 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq208 := @RankCircuits.Cash.Proof.left1 ℝ _ qq120 qq117 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq116) RankCircuits.Cash.Proof.z qq120 qq207 (@RankCircuits.Cash.Proof.azr ℝ qq11 qq120)
   have qq209 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq208 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq120 qq124)
   have qq210 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq110 qq205) (RankCircuits.Cash.Proof.node qq120 qq124)
   have qq211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq206 qq209 qq210
   have qq212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq128 qq202 qq211
   have qq213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq88 rfl
   have qq214 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq11 2) qq213
   have qq215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq44) rfl
   have qq216 := @RankCircuits.Cash.Proof.normMul ℝ _ qq5 ((2)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ qq44) qq39 qq214 qq215
   have qq217 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq11 qq5 2) qq216
   have qq218 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq34 qq217 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq219 := @RankCircuits.Cash.Proof.normAtom ℝ qq11 (Seal.resets s r)
   let qq220 := RankCircuits.Cash.Proof.pre (Seal.resets s r) 1 RankCircuits.Cash.Proof.eps
   have qq221 := RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq220)
   have qq222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq221 rfl
   have qq223 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq7) qq219 qq222
   have qq224 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq218 qq223 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq225 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq226 := RankCircuits.Cash.Proof.normNeg _ _ _ qq129 qq225
   let qq227 := RankCircuits.Cash.Proof.pre qq7 1 qq220
   let qq228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq227
   let qq229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq139
   let qq230 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq44)
   have qq231 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq229 qq228) qq230
   have qq232 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq228 qq229) qq231
   have qq233 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq224 qq226 qq232
   have qq234 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq233 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq9) (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq230 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ qq229 qq228 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq228 _) (@RankCircuits.Cash.Proof.aj ℝ _ qq229 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq230))
   let qq235 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
   let qq236 := RankCircuits.Cash.Proof.node qq235 qq228
   let qq237 := RankCircuits.Cash.Proof.pre qq9 1 RankCircuits.Cash.Proof.eps
   let qq238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq237
   have qq239 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq228 qq235) (@RankCircuits.Cash.Proof.aj ℝ qq11 qq236 qq238)
   let qq240 := RankCircuits.Cash.Proof.node qq236 qq238
   have qq241 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq239 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq229 qq240)
   have qq242 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq229 qq240) qq230
   have qq243 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq241 qq242
   have qq244 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq245 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq10 qq51 qq235 (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq10) qq244
   have qq246 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq234 qq245 qq243
   have qq248 := Grains.Proof.pre_pos _ 1 _ qq23 Grains.Proof.eps_pos
   have qq249 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq220)
   have qq250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 qq249) (@Eq.refl Bool true)
   have qq251 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq50)
   have qq252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq251 rfl
   let qq253 := RankCircuits.Cash.Proof.pre qq8 1 qq50
   let qq254 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq253
   let qq255 := RankCircuits.Cash.Proof.pre qq8 1 qq220
   let qq256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 qq255)
   have qq257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq252 qq250 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq254 qq256)
   have qq258 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq237)
   have qq259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq258 rfl
   let qq260 := RankCircuits.Cash.Proof.node qq254 qq256
   let qq261 := RankCircuits.Cash.Proof.pre qq8 1 qq237
   let qq262 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq261
   have qq263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq257 qq259 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq260 qq262)
   have qq264 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq139)
   have qq265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq264 rfl
   let qq266 := RankCircuits.Cash.Proof.pre qq8 1 qq139
   let qq267 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq266
   let qq268 := RankCircuits.Cash.Proof.node qq262 qq260
   have qq269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq265 qq263 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq267 qq268)
   have qq270 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq41)
   have qq271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq270 rfl
   have qq272 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq44)
   have qq273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq272 rfl
   let qq274 := RankCircuits.Cash.Proof.pre qq8 1 qq41
   let qq275 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq274
   let qq276 := RankCircuits.Cash.Proof.pre qq8 1 qq44
   let qq277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq276
   have qq278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq271 qq273 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq275 qq277)
   let qq279 := RankCircuits.Cash.Proof.node qq275 qq277
   have qq280 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq268 qq267) qq279
   have qq281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq269 qq278 qq280
   have qq283 := RankCircuits.Cash.Proof.preL qq8 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq237)
   have qq284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq283 rfl
   have qq285 := @RankCircuits.Cash.Proof.ajs ℝ qq11 qq262 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq286 := Grains.Proof.invert qq8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps)) qq238 qq262 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq262) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq8) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq9) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq248 rfl) qq284 qq285
   have qq287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq261) (@Eq.refl Bool true)
   have qq288 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq261)
   have qq289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq185 qq287 qq288
   have qq290 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq260
   have qq291 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq292 := @RankCircuits.Cash.Proof.azr ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq293 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq261) qq262 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq291 qq292
   have qq294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq293 qq290
   let qq295 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq260
   have qq296 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq294 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq295 qq267)
   have qq297 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq295 qq267) qq279
   have qq298 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq296 qq297
   have qq300 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq255 RankCircuits.Cash.Proof.eps qq255 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq255)
   have qq301 := @RankCircuits.Cash.Proof.preL ℝ _ qq7 qq255 qq190 (RankCircuits.Cash.Proof.pre qq3 2 qq255) 1 qq300
   have qq302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq301 (@Eq.refl Bool true)
   have qq303 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq253 RankCircuits.Cash.Proof.eps qq253 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq253)
   have qq304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq303 (@Eq.refl Bool true)
   let qq305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq253)
   let qq306 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 qq255))
   have qq307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq304 qq302 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq305 qq306)
   have qq308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq191 qq307 (@RankCircuits.Cash.Proof.ajs ℝ _ qq194 _)
   have qq309 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq266 RankCircuits.Cash.Proof.eps qq266 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq266)
   have qq310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq309 (@Eq.refl Bool true)
   have qq311 := @RankCircuits.Cash.Proof.ajs ℝ qq11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node qq305 qq306) qq194) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq266))
   have qq312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq308 qq310 qq311
   have qq313 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq274 RankCircuits.Cash.Proof.eps qq274 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq274)
   have qq314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 (@Eq.refl Bool true)
   have qq315 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 qq276 RankCircuits.Cash.Proof.eps qq276 2 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq276)
   have qq316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq315 (@Eq.refl Bool true)
   let qq317 := RankCircuits.Cash.Proof.pre qq3 2 qq276
   have qq318 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq3 2 qq274)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq317)
   have qq319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq314 qq316 qq318
   have qq320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq312 qq319 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq322 := RankCircuits.Cash.Proof.pre qq8 1 qq27
   have qq323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq322) (@Eq.refl Bool true)
   have qq324 := RankCircuits.Cash.Proof.preL qq3 _ _ _ 2 (RankCircuits.Cash.Proof.preR qq8 _ _ _ 1 qq96)
   have qq325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq324 rfl
   have qq326 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq322) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq317)
   have qq327 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq323 qq325 qq326
   have qq329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 _ qq25 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq266 qq25 _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq139 _ qq139 1 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq139)))) rfl
   have qq330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 qq322 qq25 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq27 _ qq27 1 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq27))) rfl
   let qq331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq8 201 qq27))
   let qq332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 201 qq139)))
   have qq333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq330 qq329 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq331 qq332)
   have qq334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 _ qq25 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq253 qq25 _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq50 _ qq50 1 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq50)))) rfl
   have qq335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq7 _ qq25 _ 1 1 (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq255 qq25 _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq220 _ qq220 1 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq220)))) rfl
   have qq336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq334 qq335 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 qq190 qq25 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ qq3 _ qq25 qq25 2
     (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq25))) rfl
   let qq338 := RankCircuits.Cash.Proof.pre qq7 2 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 201 qq220))
   let qq339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 201 qq50)))
   let qq340 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 qq25))
   have qq341 := @RankCircuits.Cash.Proof.ajs ℝ qq11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq338) qq339) qq340
   have qq342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq336 qq337 qq341
   have qq343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq333 qq342 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 _ qq25 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ qq3 qq274 qq25 _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq41 _ qq41 1 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq41)))) rfl
   have qq345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq343 qq344 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq346 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ qq19 qq24) rfl
   have qq348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq221 rfl
   have qq349 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 (RankCircuits.Cash.Proof.pre qq7 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq350 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq7) qq349
   have qq351 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq350 qq219 qq348
   let qq352 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq227
   have qq353 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq351 qq135 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq352 qq140)
   have qq354 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq355 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq47 qq49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) (@RankCircuits.Cash.Proof.normAtom ℝ qq11 qq47) qq354
   have qq356 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq352 qq140) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq48)
   have qq357 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq353 qq355 qq356
   have qq358 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq357 (resets e n r)
   have qq359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq7 qq220 qq25 _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq8 qq220 _ qq220 200
     (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq220))) rfl
   let qq360 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq8 200 qq220))
   have qq361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq359 qq147 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq360 qq151)
   have qq362 := RankCircuits.Cash.Proof.preR qq8 _ _ _ 200 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq48)
   have qq363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq362 rfl
   let qq364 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq118
   have qq365 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq360 qq151) qq364
   have qq366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq361 qq363 qq365
   have qq367 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq358 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq24 rfl) qq366
   have qq368 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq360
   have qq369 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq370 := @RankCircuits.Cash.Proof.left1 ℝ _ qq360 qq151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq150) RankCircuits.Cash.Proof.z qq360 qq369 (@RankCircuits.Cash.Proof.azr ℝ qq11 qq360)
   have qq371 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq370 qq368
   have qq372 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq360) qq364
   have qq373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq371 qq372
   have qq374 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq367 (RankCircuits.Cash.Proof.heqMul _ _ _ qq184 qq188) qq373
   have qq375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preB ℝ _ qq7 _ _ _ 1 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq3 _ _ _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq220 _ qq220 200 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq220)))) rfl
   let qq376 := RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps))
   have qq377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq376) (@Eq.refl Bool true)
   let qq378 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq376
   have qq379 := @RankCircuits.Cash.Proof.aj ℝ qq11 qq378 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq338)
   have qq380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq377 qq375 qq379
   have qq381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ qq7 qq118 _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq3 qq118 _ _ 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 qq48 _ qq48 200 1 (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq48)))) rfl
   have qq382 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq380 qq381 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq383 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (@Grains.Proof.pre_pos qq7 1 _ qq19 (@Grains.Proof.pre_pos qq3 2 _ (Grains.Proof.lower _ _ _ qq19 qq20) qq248)) rfl
   have qq384 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq374 qq383 qq382
   let qq385 := RankCircuits.Cash.Proof.node qq378 qq331
   have qq386 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq331 qq378) (@RankCircuits.Cash.Proof.aj ℝ qq11 qq332 qq385)
   have qq387 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq338 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq388 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq338) qq339 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq338) RankCircuits.Cash.Proof.z qq339 qq387 (@RankCircuits.Cash.Proof.azl ℝ qq11 qq339)
   have qq389 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq388 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq340 qq339)
   let qq390 := RankCircuits.Cash.Proof.node qq332 qq385
   let qq391 := RankCircuits.Cash.Proof.node qq340 qq339
   have qq392 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq386 qq389 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq390 qq391)
   let qq393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 201 qq41)))
   let qq394 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre qq7 1 (RankCircuits.Cash.Proof.pre qq3 2 (RankCircuits.Cash.Proof.pre qq8 201 qq48)))
   have qq395 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq390 qq391) (RankCircuits.Cash.Proof.node qq393 qq394)
   have qq396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq392 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq393 qq394) qq395
   have qq398 := @RankCircuits.Cash.Proof.preB ℝ _ qq8 RankCircuits.Cash.Proof.eps qq50 qq50 1 200 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq50)
   have qq399 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre qq8 200 qq50) (RankCircuits.Cash.Proof.pre qq8 201 qq50) 2 qq398
   have qq400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 qq399) rfl
   have qq401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.preR ℝ _ qq3 _ _ qq25 2
     (@RankCircuits.Cash.Proof.preB ℝ _ qq8 _ _ _ 1 199 qq88))) rfl
   have qq402 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq400 qq401 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq339 qq340)
   have qq403 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 1 200 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq139)
   have qq404 := RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 (RankCircuits.Cash.Proof.preR qq3 _ _ _ 2 qq403)
   have qq405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq404 rfl
   have qq406 := @RankCircuits.Cash.Proof.epsR ℝ qq11 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps)
   have qq407 := RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 (RankCircuits.Cash.Proof.preR qq3 _ _ _ 2 qq406)
   have qq408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq407 (@Eq.refl Bool true)
   have qq409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preL ℝ _ qq7 _ qq30 _ 1 (@RankCircuits.Cash.Proof.preB ℝ _ qq8 _ qq27 qq27 1 200
     (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq27))) rfl
   have qq410 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq408 qq409 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq378 qq331)
   have qq411 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq405 qq410 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq332 qq385)
   have qq412 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq402 qq411 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq391 qq390)
   have qq413 := @RankCircuits.Cash.Proof.preB ℝ _ qq8 RankCircuits.Cash.Proof.eps qq48 qq48 1 200 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq48)
   have qq414 := @RankCircuits.Cash.Proof.preR ℝ _ qq3 (RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps) qq118 (RankCircuits.Cash.Proof.pre qq8 201 qq48) 2 qq413
   have qq415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 qq414) rfl
   have qq416 := RankCircuits.Cash.Proof.preB qq8 _ _ _ 1 200 (@RankCircuits.Cash.Proof.epsL ℝ qq11 qq41)
   have qq417 := RankCircuits.Cash.Proof.preL qq7 _ _ _ 1 (RankCircuits.Cash.Proof.preR qq3 _ _ _ 2 qq416)
   have qq418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq417 rfl
   have qq419 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq415 qq418 (@RankCircuits.Cash.Proof.ajs ℝ qq11 qq394 qq393)
   have qq420 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq412 qq419 qq395
   have qq421 := Grains.Proof.pos (⟨1, 0, 0⟩) _ (Grains.Proof.pre_pos _ 1 _ qq19 qq248) rfl
   have qq423 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq424 := RankCircuits.Cash.Proof.pre qq8 199 RankCircuits.Cash.Proof.eps
   let qq425 := RankCircuits.Cash.Proof.pre qq3 2 qq424
   let qq426 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq425
   have qq427 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq423 (@RankCircuits.Cash.Proof.azl ℝ qq11 qq426)
   have qq428 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq429 := @RankCircuits.Cash.Proof.aLeaf ℝ qq11 qq190 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq430 := @RankCircuits.Cash.Proof.aLeaf ℝ qq11 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let qq431 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq190
   let qq432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq30
   have qq433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq429 qq430 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq431 qq432)
   let qq434 := RankCircuits.Cash.Proof.node qq431 qq432
   have qq435 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq428 qq433 (@RankCircuits.Cash.Proof.azl ℝ qq11 qq434)
   have qq436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq427 qq435 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq426 qq434)
   have qq437 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq438 := @RankCircuits.Cash.Proof.cLeaf ℝ qq11 qq123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq439 := @RankCircuits.Cash.Proof.both ℝ _ qq120 qq124 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq119) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ qq123) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq437 qq438 qq43
   have qq440 := @RankCircuits.Cash.Proof.azr ℝ qq11 (RankCircuits.Cash.Proof.node qq426 qq434)
   have qq441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq436 qq439 qq440
   have qq444 := Grains.Proof.step _ _ _ qq22 (@Grains.Proof.head _ qq8 1000000 _ (@Grains.Proof.tail qq3 _ 64 _ qq21)) 199 200 _ 1 _ _ (Grains.Proof.nil qq8) rfl
   have qq445 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq21) 0 0 _ 1000000 qq424 qq25 qq444 rfl
   have qq446 := Grains.Proof.step _ _ _ qq19 qq20 2 0 _ 63999998 qq424 qq25 qq445 rfl
   have qq447 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ qq7 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 2047999936 qq425 qq25 qq446 rfl
   have qq448 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535997952 qq425 qq25 qq447 rfl
   have qq449 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16 0 0 _ 65535997952 qq425 qq25 qq448 rfl
   have qq450 := Grains.Proof.repay 1000000 65535997952 13 qq425 qq25 (RankCircuits.Cash.Proof.node qq183 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq425))
     (Grains.Proof.b_one 1000000 rfl) qq449 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq183)
   have qq451 := @RankCircuits.Cash.Proof.hpos ℝ qq11 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have qq452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq25) rfl
   have qq453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq425) rfl
   let qq454 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq425
   have qq455 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq25) qq454
   have qq456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq452 qq453 qq455
   have qq457 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq450 qq451 qq456
   have qq458 := Grains.Proof.step _ _ _ qq22 (@Grains.Proof.head _ qq8 1000000 _ (@Grains.Proof.tail qq3 _ 64 _ qq21)) 0 200 _ 200 _ _ (Grains.Proof.nil qq8) rfl
   have qq459 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ qq19 qq20) (Grains.Proof.head _ _ _ _ qq21) 0 0 _ 200000000 RankCircuits.Cash.Proof.eps qq25 qq458 rfl
   have qq460 := Grains.Proof.step _ _ _ qq19 qq20 2 0 _ 12799999998 RankCircuits.Cash.Proof.eps qq25 qq459 rfl
   have qq461 := Grains.Proof.step _ _ _ qq18 (@Grains.Proof.head _ qq7 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 409599999936 qq190 qq25 qq460 rfl
   have qq462 := Grains.Proof.step _ _ _ qq17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 13107199997952 qq190 qq25 qq461 rfl
   have qq463 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) qq16 0 0 _ 13107199997952 qq190 qq25 qq462 rfl
   have qq464 := Grains.Proof.repay 1000000 13107199997952 13 qq190 qq25 (RankCircuits.Cash.Proof.node qq183 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ qq190))
     (Grains.Proof.b_one 1000000 rfl) qq463 rfl (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq183)
   have qq465 := @RankCircuits.Cash.Proof.hpos ℝ qq11 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have qq466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq25) rfl
   have qq467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq11 qq190) rfl
   let qq468 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq190
   have qq469 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq25) qq468
   have qq470 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq466 qq467 qq469
   have qq471 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq464 qq465 qq470
   have qq472 := @RankCircuits.Cash.Proof.aLeaf ℝ qq11 qq25 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   let qq473 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ qq25
   have qq474 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq472 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq473 qq454)
   have qq475 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq473 qq454) qq468
   have qq476 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq474 qq475
   have qq477 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq457 qq471 qq476
   have qq478 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ qq24 rfl
   have qq479 := @RankCircuits.Cash.Proof.aLeaf ℝ qq11 qq25 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 1⟩) rfl
   let qq480 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq25
   have qq481 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq479 (@RankCircuits.Cash.Proof.aj ℝ qq11 qq480 qq454)
   have qq482 := @RankCircuits.Cash.Proof.aj ℝ qq11 (RankCircuits.Cash.Proof.node qq480 qq454) qq468
   have qq483 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq481 qq482
   have qq484 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq477 qq478 qq483
   have qq486 := fun (qq1 : ¬Book.Play.burden r + qq5 / 2 + qq7 * Seal.resets s r - Seal.proceeds s r x + qq9 ≤ qq10) => have qq247 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq246
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ qq10 qq1) :); have qq282 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq247 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq248 rfl) qq281 :);
     have qq299 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq282 (RankCircuits.Cash.Proof.heqMul _ _ _ qq286 qq289) qq298 :);
     have qq321 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq299 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq64 rfl) qq320 :); have qq328 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq321
     (RankCircuits.Cash.Proof.heqMul _ _ _ qq94 qq327) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq317 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have qq347 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq328 qq346 qq345 :);
     have qq397 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq347 qq384 qq396 :); have qq422 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ qq421 qq397 qq420 :);
     have qq442 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq212 qq422 qq441 :); have qq443 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq33 qq442
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq426 qq434 _ qq431 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq426) (@RankCircuits.Cash.Proof.right1 ℝ _ qq431 qq432 _ _ qq431 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq30 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azr ℝ _ qq431)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq431)) :); have qq485 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq443 qq484
     (@RankCircuits.Cash.Proof.both ℝ _ _ qq431 _ qq468 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ qq426 qq480 qq454 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq25 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq425 _ _
     (@Eq.refl Bool true)) qq43) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq190 _ _ (@Eq.refl Bool true)) qq43) :); (RankCircuits.Cash.Proof.hfalse qq485 :)
   exact Classical.byContradiction qq486)

/-- Heat along the current rebate batch. Thus the *raw* wallet rebate
on this batch (bundle with corresponding probe prices) meets scaled target. -/
theorem Near.target_batch (n : s.Near x) (t : r.Threat E)
    {k : ℕ} (lo : P.s.T^12 ≤ k) (hi : k ≤ P.s.T^30) {K I : Shape P.g}
    (b : Bundle P.W (K.prod I))
    (fare : ∀ v, x.w.q.cost v (b.proj 0 P.s.B) = s.fare x (k • (r.row v).bag)) :
    k * s.target r x ≤ x.w.q.rebate P.s.B b := by
  let ray : Ray B := ⟨r.row,fun _ => r.job_size true,k,lo,hi⟩
  let p := n.hot ray
  have h (v) : |k * r.quoteRow p v - x.w.q.cost v (b.proj 0 P.s.B)| ≤
      k / (P.s.T : ℝ)^2 := by rw [fare]; exact n.hot_batch ray v
  have g : s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p :=
    (n.hot_pre ray).aligned.target n (n.hot_quote ray) t
  suffices f : |k * r.fast p - x.w.q.rebate P.s.B b| ≤ k / (P.s.T : ℝ) by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Db.rebate x.w.q P.s.B b
     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 : ℝ := Nat.cast (Scale.T P.s)
     have q5 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (Nat.cast k) q4
     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast k)
     let q7 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q8 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q7)
     have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q4⁻¹)) q9
     let q11 := Nat.cast k * Book.Play.fast r p - q2
     let q12 := |q11|
     let q13 := RankCircuits.Cash.Proof.pre q12 1 RankCircuits.Cash.Proof.eps
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q12) q14
     let q16 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q7
     have q17 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q5 q10) q15 q17
     have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 f
     have q20 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
     have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q20
     have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
     have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
     have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25)
     have q27 := Grains.Proof.lower _ _ _ q26 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q25))
     have q28 := Grains.Proof.pre_pos _ 1 _ q27 Grains.Proof.eps_pos
     have q29 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q13 RankCircuits.Cash.Proof.eps q13 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q13)
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 (@Eq.refl Bool true)
     have q31 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q16 RankCircuits.Cash.Proof.eps q16 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q16)
     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
     let q33 := RankCircuits.Cash.Proof.pre q4 1 q13
     let q34 := RankCircuits.Cash.Proof.pre q4 1 q16
     let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34
     have q36 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q35
     have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q30 q32 q36
     have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q19 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q37
     have q39 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)
     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q39 rfl
     have q41 := RankCircuits.Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q7)
     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q41) (@Eq.refl Bool true)
     have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q40 q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q44 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q7)
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q46 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q7)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q47 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q4⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q45 q46
     have q48 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q38 (RankCircuits.Cash.Proof.heqMul _ _ _ q47 q43) (@RankCircuits.Cash.Proof.left0 ℝ _ q35 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q35 _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q49 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (target s r x)
     have q50 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (target s r x) 1 RankCircuits.Cash.Proof.eps)
     have q51 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q50
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q49 q52
     let q54 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q55
     let q57 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (target s r x) 1 RankCircuits.Cash.Proof.eps)
     have q58 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
     have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 q56 q58
     have q61 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q54 RankCircuits.Cash.Proof.eps q54 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q54)
     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 (@Eq.refl Bool true)
     have q63 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q57 RankCircuits.Cash.Proof.eps q57 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q57)
     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
     let q65 := RankCircuits.Cash.Proof.pre q4 1 q54
     let q66 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q65
     let q67 := RankCircuits.Cash.Proof.pre q4 1 q57
     have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 q66 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
     have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q68
     have q71 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Book.Play.fast r (hot n ray))
     have q72 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Book.Play.fast r (hot n ray)) 1 RankCircuits.Cash.Proof.eps)
     have q73 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q72
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
     have q75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q71 q74
     have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
       (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q4⁻¹))) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) (@RankCircuits.Cash.Proof.mulR ℝ _ _ _ _ _ _ _ q9 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
     have q80 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q57) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q77 q78 q79
     have q81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q75 (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q80) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q82 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 (@mul_le_mul_of_nonneg_left ℝ _ _ _ _ _ _ (@IsOrderedRing.toPosMulMono ℝ _ _ Real.instIsOrderedRing) g
       (@Nat.cast_nonneg ℝ _ _ Real.instIsOrderedRing k))
     let q83 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre (Book.Play.fast r (hot n ray)) 1 RankCircuits.Cash.Proof.eps)
     have q84 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q83)
     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 rfl
     let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34
     let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 (@RankCircuits.Cash.Proof.aj ℝ q3 q88 q89)
     let q91 := RankCircuits.Cash.Proof.pre q4 1 q83
     let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     have q93 := @RankCircuits.Cash.Proof.ajs ℝ q3 q92 (RankCircuits.Cash.Proof.node q88 q89)
     have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q90 q93
     have q95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q82 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q94
     have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q97 : ℝ := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)
     have q98 := @RankCircuits.Cash.Proof.right1 ℝ _ q97 q35 q88 RankCircuits.Cash.Proof.z q97 q96 (@RankCircuits.Cash.Proof.azr ℝ q3 q97)
     have q99 := @RankCircuits.Cash.Proof.left0 ℝ _ q88 q89 (RankCircuits.Cash.Proof.node q97 q35) q97 (RankCircuits.Cash.Proof.node q97 q89) q98 (@RankCircuits.Cash.Proof.aj ℝ q3 q97 q89)
     have q100 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q97 q89) q92
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q39 rfl
     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q41) rfl
     have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@RankCircuits.Cash.Proof.aj ℝ q3 q97 q35)
     have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q95 (RankCircuits.Cash.Proof.heqMul _ _ _ q47 q103) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q99 q100)
     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := @RankCircuits.Cash.Proof.right1 ℝ _ q97 q89 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) RankCircuits.Cash.Proof.z q97 q105 (@RankCircuits.Cash.Proof.azr ℝ q3 q97)
     have q107 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.aj ℝ q3 q97 q92)
     have q108 := @RankCircuits.Cash.Proof.aj ℝ q3 q66 (RankCircuits.Cash.Proof.node q97 q92)
     have q109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q107 q108
     have q111 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q75 q56 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
     have q115 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q54) q114 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q112 q113 q79
     let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     have q117 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (RankCircuits.Cash.Proof.node q114 q116)
     have q118 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q116 q114) q117
     have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q12) (RankCircuits.Cash.Proof.normNeg _ _ _ q111 q115) q118
     have q120 := @And.right (0 ≤ |q11|) (q11 ≤ |q11| ∧ -q11 ≤ |q11| ∧ (|q11| = q11 ∨ |q11| = -q11)) (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q11)
     have q121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q119 (And.left q120)
     have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q84 rfl
     have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
     let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q91
     let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@RankCircuits.Cash.Proof.ajs ℝ q3 q125 q126)
     have q128 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.node q126 q125)
     have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q127 q128
     have q130 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q121 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q129
     have q133 := fun (q1 : ¬Nat.cast k * target s r x ≤ q2) => have q60 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q59 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q70 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q60 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q28 rfl) q69 :);
       have q110 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 q104 q109 :);
       have q131 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q110 q130 (@RankCircuits.Cash.Proof.both ℝ _ q66 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q65 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q97 q92 q126 q125 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q97 q126) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q91 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q132 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q131 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q97 q126 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) q79) :); (RankCircuits.Cash.Proof.hfalse q132 :)
     exact Classical.byContradiction q133)

  rw [r.fast_eq,Db.rebate,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [mul_left_comm (k : ℝ) (P.K.wt _),← mul_sub]
  exact (weighted_bound (r := 2*k / (P.s.T : ℝ)^2) (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        exact (by positivity : (@LE.le ℝ _ 0 (2 * Nat.cast k / Nat.cast (Scale.T P.s) ^ 2) :))))
    (fun v => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Book.Play.quoteRow r p none
                  let q3 := Book.Play.quoteRow r p (some v)
                  let q4 := Db.cost x.w.q none (Bundle.proj b 0 P.s.B)
                  let q5 := Db.cost x.w.q (some v) (Bundle.proj b 0 P.s.B)
                  let q6 := Nat.cast k * (q2 - q3) - (q4 - q5)
                  let q7 := |q6|
                  have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q9 : ℝ := Nat.cast (Scale.T P.s)
                  let q10 := q9 ^ 2
                  let q12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                  let q13 := |q6|
                  have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q12 (Nat.cast k)
                  have q15 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                  have q16 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q15
                  have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                  have q18 := @RankCircuits.Cash.Proof.epsL ℝ q12 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                  have q19 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 q18
                  have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q19 rfl
                  let q21 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)
                  let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                  let q23 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)
                  let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                  have q25 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q17 q20 (@RankCircuits.Cash.Proof.ajs ℝ q12 q22 q24)
                  have q26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normSub ℝ _ q2 q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ q3 _ _
                    (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q25
                  let q27 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                  have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q5) q28
                  let q30 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                  let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                  let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                  have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q29 (@RankCircuits.Cash.Proof.aj ℝ q12 q31 q32)
                  have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q36 := @RankCircuits.Cash.Proof.azl ℝ q12 RankCircuits.Cash.Proof.z
                  have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q36
                  have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q37) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  let q39 := RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps
                  have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q41 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q40
                  let q42 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                  let q43 := RankCircuits.Cash.Proof.node q22 q42
                  have q44 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q22 q42) (@RankCircuits.Cash.Proof.aj ℝ q12 q24 q43)
                  let q45 := RankCircuits.Cash.Proof.node q24 q43
                  let q46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                  let q47 := RankCircuits.Cash.Proof.node q46 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                  have q48 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.aj ℝ q12 q45 q47)
                  have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q38 q41 q48
                  have q51 := fun (q11 : q13 = q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q49 q11
                  have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q55 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q53 q54 q36
                  have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q56 q28 q36
                  have q58 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q57 q36
                  have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q58) q41 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q42 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q42 _ _
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q42) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                  have q61 := fun (q52 : q13 = -q6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q59 q52
                  have q62 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q6)
                  have q64 := @RankCircuits.Cash.Rules.div_rule ℝ q12 (Nat.cast k) q10
                  let q65 := RankCircuits.Cash.Proof.pre q10⁻¹ 1 RankCircuits.Cash.Proof.eps
                  have q66 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q12 q65)
                  have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 (@Eq.refl Bool true)
                  have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q67
                  let q69 := Nat.cast k * q2 - q4
                  let q70 := |q69|
                  let q71 := RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps
                  have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q73 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) q72
                  let q74 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q65
                  let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                  have q76 := @RankCircuits.Cash.Proof.aj ℝ q12 q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71)
                  have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q64 q68) q73 q76
                  have q78 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q77 (h none)
                  have q79 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                  have q80 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q79
                  have q81 := Grains.Proof.lower _ _ _ q80 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                  have q82 := Grains.Proof.lower _ _ _ q81 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q83 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q84 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                  have q85 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q82 q83) (Grains.Proof.head _ _ _ _ q84)
                  have q86 := Grains.Proof.lower _ _ _ q85 (@Grains.Proof.head _ q9 1000000 _ (@Grains.Proof.tail _ _ 64 _ q84))
                  have q87 := Grains.Proof.pre_pos _ 2 _ q86 Grains.Proof.eps_pos
                  have q88 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q74 RankCircuits.Cash.Proof.eps q74 2 (@RankCircuits.Cash.Proof.epsR ℝ q12 q74)
                  have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 (@Eq.refl Bool true)
                  have q90 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q71 RankCircuits.Cash.Proof.eps q71 2 (@RankCircuits.Cash.Proof.epsR ℝ q12 q71)
                  have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q90 (@Eq.refl Bool true)
                  let q92 := RankCircuits.Cash.Proof.pre q9 2 q74
                  let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                  let q94 := RankCircuits.Cash.Proof.pre q9 2 q71
                  have q95 := @RankCircuits.Cash.Proof.ajs ℝ q12 q93 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q94)
                  have q96 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q91 q95
                  have q97 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q78 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q96
                  have q98 := @RankCircuits.Cash.Proof.epsL ℝ q12 RankCircuits.Cash.Proof.eps
                  have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q98) rfl
                  have q100 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q9)) q99
                  have q101 := RankCircuits.Cash.Proof.preL q9 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q12 q65)
                  have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 (@Eq.refl Bool true)
                  have q103 := @RankCircuits.Cash.Proof.ajs ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 2 q65)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                  have q104 := Grains.Proof.invert _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q102 q103
                  let q105 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps
                  have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q105) rfl
                  have q107 := @RankCircuits.Cash.Proof.preR ℝ _ (Nat.cast k) q65 RankCircuits.Cash.Proof.eps q65 1 (@RankCircuits.Cash.Proof.epsR ℝ q12 q65)
                  have q108 := @RankCircuits.Cash.Proof.preL ℝ _ q9 q65 q105 q74 2 q107
                  have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q108 (@Eq.refl Bool true)
                  have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q109 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q97 (RankCircuits.Cash.Proof.heqMul _ _ _ q104 q110) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                    (@RankCircuits.Cash.Proof.left1 ℝ _ _ q93 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                  have q112 := @RankCircuits.Cash.Rules.div_rule ℝ q12 (2 * Nat.cast k) q10
                  have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q105) rfl
                  have q114 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q12 2) q14 q113
                  have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q66 rfl
                  have q116 := @RankCircuits.Cash.Proof.normMul ℝ _ (2 * Nat.cast k) (q10⁻¹) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q105) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q74) q114
                    (@RankCircuits.Cash.Proof.normAtom ℝ q12 (q10⁻¹)) q115
                  have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q74 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                  have q118 := @RankCircuits.Cash.Proof.normNeg ℝ _ (2 * Nat.cast k / q10) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q74) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q74) (Eq.trans q112 q116) q117
                  have q119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q7) q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                  have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q88 rfl
                  have q122 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q39 RankCircuits.Cash.Proof.eps q39 2 (@RankCircuits.Cash.Proof.epsR ℝ q12 q39)
                  have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 (@Eq.refl Bool true)
                  let q124 := RankCircuits.Cash.Proof.pre q9 2 q39
                  let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q124
                  have q126 := @RankCircuits.Cash.Proof.aj ℝ q12 q125 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q92)
                  have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q121 q126
                  have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q12 q105) rfl
                  have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q108 rfl
                  let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105
                  have q132 := @RankCircuits.Cash.Proof.aj ℝ q12 q131 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q92)
                  have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q130 q132
                  have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q92 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                  have q135 := @RankCircuits.Cash.Proof.azr ℝ q12 (RankCircuits.Cash.Proof.node q125 q131)
                  have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q125 q131) q134 q135
                  have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                  have q139 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q3) q138
                  let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                  have q141 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q139 q29 (@RankCircuits.Cash.Proof.aj ℝ q12 q140 q32)
                  have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q35 q36
                  have q144 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q141 q143) (@RankCircuits.Cash.Proof.both ℝ _ q24 _ q140 q32 _ _ _ q53 q28 q36)
                  let q145 := Nat.cast k * q3 - q5
                  let q146 := |q145|
                  let q147 := RankCircuits.Cash.Proof.pre q146 1 RankCircuits.Cash.Proof.eps
                  let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147
                  have q149 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q140 q148) q32
                  have q150 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q148 q140) q149
                  have q151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q146) q144 q150
                  have q152 := @And.right (0 ≤ |q145|) (q145 ≤ |q145| ∧ -q145 ≤ |q145| ∧ (|q145| = q145 ∨ |q145| = -q145)) (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q145)
                  have q153 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q151 (And.left (And.right q152))
                  have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q23) rfl
                  have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q21) rfl
                  have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q39) rfl
                  let q157 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                  let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                  have q159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@RankCircuits.Cash.Proof.aj ℝ q12 q157 q158)
                  let q160 := RankCircuits.Cash.Proof.node q157 q158
                  have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q159 (@RankCircuits.Cash.Proof.aj ℝ q12 q140 q160)
                  have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q30) rfl
                  have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q27) rfl
                  have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@RankCircuits.Cash.Proof.aj ℝ q12 q31 q32)
                  let q165 := RankCircuits.Cash.Proof.node q31 q32
                  have q166 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q140 q160) q165
                  have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q164 q166
                  have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q23) rfl
                  have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q21) rfl
                  have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q39) rfl
                  have q171 := @RankCircuits.Cash.Proof.mulL ℝ _ q157 q158 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q22 q42 q43 q169 q170 (@RankCircuits.Cash.Proof.aj ℝ q12 q22 q42)
                  have q172 := @RankCircuits.Cash.Proof.mulL ℝ _ q140 q160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q24 q43 q45 q168 q171 (@RankCircuits.Cash.Proof.aj ℝ q12 q24 q43)
                  have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q30) rfl
                  have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q12 q27) rfl
                  have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@RankCircuits.Cash.Proof.aj ℝ _ q46 _)
                  have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q175 (@RankCircuits.Cash.Proof.aj ℝ q12 q45 q47)
                  let q178 := RankCircuits.Cash.Proof.node q148 q42
                  have q179 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q12 q148 q42) (@RankCircuits.Cash.Proof.aj ℝ q12 q22 q178)
                  let q180 := RankCircuits.Cash.Proof.node q22 q178
                  have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q179 (@RankCircuits.Cash.Proof.azl ℝ q12 q180)
                  have q182 := @RankCircuits.Cash.Proof.right1 ℝ _ q46 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) q32 RankCircuits.Cash.Proof.z q46 q35 (@RankCircuits.Cash.Proof.azr ℝ q12 q46)
                  have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ q12 q180 q46)
                  have q185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q54 q56 q36
                  have q186 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q4 q22 q46 _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q2 _ _ q22 q14 (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) q17)
                    (@RankCircuits.Cash.Proof.normNeg ℝ _ q4 q31 q46 (@RankCircuits.Cash.Proof.normAtom ℝ q12 q4) q34) (@RankCircuits.Cash.Proof.aj ℝ _ q22 q46)) q185
                  have q187 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) q186 (@RankCircuits.Cash.Proof.right1 ℝ _ q157 q31 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q31)
                    (@RankCircuits.Cash.Proof.aj ℝ _ q157 _))
                  have q188 := @And.right (0 ≤ |q69|) (q69 ≤ |q69| ∧ -q69 ≤ |q69| ∧ (|q69| = q69 ∨ |q69| = -q69)) (@RankCircuits.Cash.Rules.abs_rule ℝ q12 q69)
                  have q189 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q187 (And.left q188)
                  have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                  have q192 := @RankCircuits.Cash.Proof.preR ℝ _ q9 q147 RankCircuits.Cash.Proof.eps q147 2 (@RankCircuits.Cash.Proof.epsR ℝ q12 q147)
                  have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 (@Eq.refl Bool true)
                  let q194 := RankCircuits.Cash.Proof.pre q9 2 q147
                  let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                  let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q124
                  have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q191 (@RankCircuits.Cash.Proof.ajs ℝ q12 q195 q196)
                  have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
                  let q199 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                  have q200 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.node q196 q195) q199
                  have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q200
                  have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q204 := @RankCircuits.Cash.Proof.normNeg ℝ _ q146 q148 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q147) (@RankCircuits.Cash.Proof.normAtom ℝ q12 q146) q203
                  have q205 := @RankCircuits.Cash.Proof.ajs ℝ q12 q75 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q147)
                  have q206 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q64 q68) q204 q205
                  have q207 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q206 (h (some v))
                  have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q192 rfl
                  have q209 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q194) q93
                  have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q89 q209
                  have q211 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q207 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q210
                  have q212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q211 (RankCircuits.Cash.Proof.heqMul _ _ _ q104 q110) (@RankCircuits.Cash.Proof.both ℝ _ _ q93 _ _ _ _ _
                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q92 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                  have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q215 := @RankCircuits.Cash.Proof.aLeaf ℝ q12 q105 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q216 := @RankCircuits.Cash.Proof.azl ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
                  have q217 := @RankCircuits.Cash.Proof.both ℝ _ q125 q131 q196 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105) (RankCircuits.Cash.Proof.leaf
                    ⟨0, 1, 0⟩ q105) q214 q215 q216
                  have q218 := @RankCircuits.Cash.Proof.aj ℝ q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q199
                  have q219 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q196 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105)) q199 (RankCircuits.Cash.Proof.node q125 q131) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
                    (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q199) q217 q218
                  have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q12 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q34 q36
                  have q226 := @RankCircuits.Cash.Proof.normNeg ℝ _ (-q69) (RankCircuits.Cash.Proof.node q157 q31) (RankCircuits.Cash.Proof.node q22 q46) q186 q225
                  let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                  have q228 := @RankCircuits.Cash.Proof.aj ℝ q12 q22 (RankCircuits.Cash.Proof.node q46 q227)
                  have q229 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q12 q227 q46) q228
                  have q230 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q70) q226 q229
                  have q231 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q230 (And.left (And.right q188))
                  have q232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q146 q145 q148 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q12 q146)
                    (RankCircuits.Cash.Proof.normNeg _ _ _ q141 q143) (@RankCircuits.Cash.Proof.right0 ℝ _ q24 _ q148 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q148 q24) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.left q152)
                  let q233 := RankCircuits.Cash.Proof.node q157 q178
                  have q234 := @RankCircuits.Cash.Proof.right1 ℝ _ q157 q42 q148 q178 q233 (@RankCircuits.Cash.Proof.aj ℝ q12 q148 q42) (@RankCircuits.Cash.Proof.aj ℝ q12 q157 q178)
                  have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q53 q234 (@RankCircuits.Cash.Proof.azl ℝ q12 q233)
                  have q236 := @RankCircuits.Cash.Proof.right1 ℝ _ q31 q32 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27) RankCircuits.Cash.Proof.z q31 q28 (@RankCircuits.Cash.Proof.azr ℝ q12 q31)
                  have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q235 q236 (@RankCircuits.Cash.Proof.aj ℝ q12 q233 q31)
                  have q246 := fun (q1 : ¬q7 ≤ 2 * Nat.cast k / q10) => have q120 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 (@RankCircuits.Cash.Proof.negLE ℝ _ q7 _ q1) :);
                    have q128 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q120 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q127 :); have q137 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q128
                    (RankCircuits.Cash.Proof.heqMul _ _ _ q104 q133) q136 :); have q222 := (fun (q63 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q45 q47)) =>
                    have q177 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q63 q167) q176 :); have q184 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q153 q177 q183 :);
                    have q190 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q184 q189 (@RankCircuits.Cash.Proof.both ℝ _ q180 q46 q157 _ q178 _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q22 q178 q157 _ q178 q54
                    (@RankCircuits.Cash.Proof.azl ℝ _ q178)) (@RankCircuits.Cash.Proof.right0 ℝ _ q31 _ q46 _ _ q56 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q178 _)) :);
                    have q202 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q190 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q201 :);
                    have q213 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q202 q212 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q199 _ _ _
                    (@RankCircuits.Cash.Proof.both ℝ _ q196 q195 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q196 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q194 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q199)) :); have q220 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 q213 q219 :);
                    have q221 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q111 q220 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q199 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q105 _ _
                    (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q94 _ _ (@Eq.refl Bool true)) q36) :); (RankCircuits.Cash.Proof.hfalse q221 :) :); have q244 := (fun
                    (q223 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q140 (RankCircuits.Cash.Proof.node q157 q42)) q165)) =>
                    have q238 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q232 q223 q237 :); have q239 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q231 q238
                    (@RankCircuits.Cash.Proof.both ℝ _ q22 _ q233 q31 q178 q227 _ (@RankCircuits.Cash.Proof.right0 ℝ _ q157 q178 q22 _ q178 q54 (@RankCircuits.Cash.Proof.azl ℝ _ q178))
                    (@RankCircuits.Cash.Proof.left0 ℝ _ q46 q227 q31 _ q227 q56 (@RankCircuits.Cash.Proof.azl ℝ _ q227)) (@RankCircuits.Cash.Proof.aj ℝ _ q178 q227)) :);
                    have q240 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q239 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q87 rfl) q201 :);
                    have q241 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q240 q212 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q199 _ _ _
                    (@RankCircuits.Cash.Proof.both ℝ _ q196 q195 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q196 _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q194 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                    (@RankCircuits.Cash.Proof.aj ℝ _ _ q199)) :); have q242 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 q241 q219 :);
                    have q243 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q111 q242 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q199 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q105 _ _
                    (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q94 _ _ (@Eq.refl Bool true)) q36) :); (RankCircuits.Cash.Proof.hfalse q243 :) :); (Or.elim (Or.imp q51 q61 (And.right (And.right q62))) q222 q244 :)
                  exact Classical.byContradiction q246))).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : ℝ := Nat.cast P.s.l
                                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q4 : ℝ := Nat.cast (Scale.T P.s)
                                                                     let q5 := q4 ^ 2
                                                                     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                     have q7 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast k)
                                                                     have q8 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                                                     have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q8
                                                                     let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps
                                                                     have q11 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                     have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q7 q9 q11
                                                                     have q13 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 (@RankCircuits.Cash.Rules.natNonneg ℝ q6 k)
                                                                     have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                                     have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                                                                     have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                                     have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))))
                                                                     have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                                     have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                                                                     have q21 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 0 1 _ 1 _ _ (Grains.Proof.nil q4) rfl
                                                                     let q22 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                                                     have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 0 0 _ 1000000 RankCircuits.Cash.Proof.eps q22 q21 rfl
                                                                     have q24 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 64000000 RankCircuits.Cash.Proof.eps q22 q23 rfl
                                                                     have q25 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head q2 _ 32 _ (@Grains.Proof.tail _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s))))) 0 0 _ 2048000000 RankCircuits.Cash.Proof.eps q22 q24 rfl
                                                                     have q26 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ q2 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                                       (Scale.grain P.s)))) 1 0 _ 65535999999 RankCircuits.Cash.Proof.eps q22 q25 rfl
                                                                     let q27 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                                                     have q28 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                                       (@Scale.grain _))) 0 0 _ 65535999999 q27 q22 q26 rfl
                                                                     let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                                     have q30 := Grains.Proof.repay 1000000 65535999999 13 q27 q22 (RankCircuits.Cash.Proof.node q29 (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q27)) (Grains.Proof.b_one 1000000 rfl) q28 rfl
                                                                       (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                     have q31 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                                     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q22) rfl
                                                                     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                                       (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q27) rfl
                                                                     let q34 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q27
                                                                     have q35 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q22) q34
                                                                     have q36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q32 q33 q35
                                                                     have q37 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q31 q36
                                                                     have q38 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ q4 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
                                                                     have q39 := Grains.Proof.pre_pos _ 1 _ q38 Grains.Proof.eps_pos
                                                                     have q40 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q39 rfl
                                                                     have q41 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q22 (⟨1, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨499999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                                       (⟨1, 0, 0⟩) rfl
                                                                     have q42 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q41 (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q34)
                                                                     have q43 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q37 q40 q42
                                                                     have q44 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                                     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                                     have q46 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
                                                                     have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q46 rfl
                                                                     let q48 := RankCircuits.Cash.Proof.pre q4 1 q10
                                                                     let q49 := RankCircuits.Cash.Proof.pre q2 1 q10
                                                                     have q50 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q49)
                                                                     have q51 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q45 q47 q50
                                                                     have q52 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q43 q51
                                                                     have q53 := @RankCircuits.Cash.Rules.div_rule ℝ q6 (2 * Nat.cast k) q5
                                                                     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q10) rfl
                                                                     have q55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q7 q54
                                                                     let q56 := RankCircuits.Cash.Proof.pre q5⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                     have q57 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q56)
                                                                     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q57 (@Eq.refl Bool true)
                                                                     have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) q58
                                                                     let q60 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q56
                                                                     have q61 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q60)
                                                                     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q61 (@Eq.refl Bool true)
                                                                     have q63 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (Eq.trans q53 q59) q62
                                                                     have q64 := @RankCircuits.Cash.Rules.div_rule ℝ q6 (Nat.cast k) q4
                                                                     let q65 := RankCircuits.Cash.Proof.pre q4⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                                     have q66 := RankCircuits.Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q65)
                                                                     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                                                     have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q7 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) q67
                                                                     let q69 := RankCircuits.Cash.Proof.pre (Nat.cast k) 1 q65
                                                                     have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q71 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q64 q68) q70
                                                                     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q63 q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                     have q74 := Grains.Proof.pre_pos _ 2 _ q38 Grains.Proof.eps_pos
                                                                     have q75 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q60 RankCircuits.Cash.Proof.eps q60 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q60)
                                                                     have q76 := @RankCircuits.Cash.Proof.preL ℝ _ q2 q60 (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.pre q4 2 q60) 1 q75
                                                                     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q76 (@Eq.refl Bool true)
                                                                     have q78 := @RankCircuits.Cash.Proof.preR ℝ _ q4 q69 RankCircuits.Cash.Proof.eps q69 2 (@RankCircuits.Cash.Proof.epsR ℝ q6 q69)
                                                                     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 (@Eq.refl Bool true)
                                                                     let q80 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q4 2 q60)
                                                                     have q81 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q69))
                                                                     have q82 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q79 q81
                                                                     have q84 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)
                                                                     have q85 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                                                     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q85) rfl
                                                                     have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q86
                                                                     have q88 := RankCircuits.Cash.Proof.preL q4 _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ q6 q56)
                                                                     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                                                     have q90 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 q56)) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                     have q91 := Grains.Proof.invert _ _ _ _ _ q87 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q5⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q89 q90
                                                                     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q49) (@Eq.refl Bool true)
                                                                     have q93 := @RankCircuits.Cash.Proof.preR ℝ _ (Nat.cast k) q56 RankCircuits.Cash.Proof.eps q56 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q56)
                                                                     have q94 := @RankCircuits.Cash.Proof.preL ℝ _ q4 q56 q10 q60 2 q93
                                                                     have q95 := @RankCircuits.Cash.Proof.preR ℝ _ q2 (RankCircuits.Cash.Proof.pre q4 2 q56) q10 (RankCircuits.Cash.Proof.pre q4 2 q60) 1 q94
                                                                     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q95 rfl
                                                                     have q97 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q49) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q80)
                                                                     have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q96 q97
                                                                     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q44) rfl
                                                                     have q101 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q69)
                                                                     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q101 rfl
                                                                     let q103 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q48)
                                                                     let q104 := RankCircuits.Cash.Proof.pre q4 3 q69
                                                                     have q105 := @RankCircuits.Cash.Proof.aj ℝ q6 q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q104)
                                                                     have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q102 q105
                                                                     have q108 := RankCircuits.Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q65)
                                                                     have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 2 q108) (@Eq.refl Bool true)
                                                                     let q110 := RankCircuits.Cash.Proof.pre q4 2 q10
                                                                     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q110) (@Eq.refl Bool true)
                                                                     let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110
                                                                     have q113 := @RankCircuits.Cash.Proof.aj ℝ q6 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104)
                                                                     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q109 q113
                                                                     have q115 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q65)
                                                                     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                                                     have q117 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 q65)) (RankCircuits.Cash.Proof.leaf
                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                     have q118 := Grains.Proof.invert _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q4⁻¹)) (Grains.Proof.pos
                                                                       (⟨1, 0, 0⟩) _ q39 rfl) q116 q117
                                                                     have q120 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                                                     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
                                                                     have q122 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
                                                                     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q122) rfl
                                                                     have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q123 q121 (@RankCircuits.Cash.Proof.aj ℝ q6 q103 q112)
                                                                     have q127 := fun (q1 : ¬q2 * (2 * Nat.cast k / q5) ≤ Nat.cast k / q4) => have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q72
                                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q83 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q73 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q74 rfl) q82 :);
                                                                       have q99 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q83 (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q98)
                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q80 _ _ (@Eq.refl Bool true))
                                                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q107 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q99
                                                                       (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q106 :); have q119 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q107
                                                                       (RankCircuits.Cash.Proof.heqMul _ _ _ q118 q114) (@RankCircuits.Cash.Proof.both ℝ _ q103 _ q112 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q103 q112)
                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q104 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) :);
                                                                       have q125 := (Grains.Proof.reduce RankCircuits.Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q39 rfl) q119 q124 :);
                                                                       have q126 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q52 q125 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _ (@Eq.refl Bool true)) q8) :);
                                                                       (RankCircuits.Cash.Proof.hfalse q126 :)
                                                                     exact Classical.byContradiction q127))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
