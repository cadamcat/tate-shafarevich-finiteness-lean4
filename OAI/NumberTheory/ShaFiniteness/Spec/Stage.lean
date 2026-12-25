-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Spec.Action
public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
public import OAI.NumberTheory.ShaFiniteness.Spec.Starter
import OAI.NumberTheory.ShaFiniteness.Spec.Closure
import OAI.NumberTheory.ShaFiniteness.Spec.Pole
import OAI.NumberTheory.ShaFiniteness.Spec.Avoid
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# One common field and arena
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Filter Module

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- A single request field, before taking the batch. -/
structure Source (E : Geo) (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  grid_le : grid u.D ≤ Defined E L
  unram : Unram L p
  logdeg : log (finrank ℚ L) ≤ u.P ^ 110
  disc : rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

def mark : u.Γ →+ Pt :=
  (grid u.D).subtype.comp Grid.ofPair.toAddMonoidHom

lemma mark_grid (t : u.Γ) : mark t ∈ grid u.D := (Grid.ofPair t).property

structure Centered (B : Arena E u K) : Prop where
  iso (t) : (B.iso t).val = mark t
  act (σ) (t) : mark (B.action σ t) = E.auto (above σ) (mark t)

/-- Status of a single request field inside the final arena. -/
structure Ready (B : Arena E u K) (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : rdLog L ≤ u.P ^ 900
  protect : ∀ q, B.Hot q → ¬Unram L q →
    Opens K q B.theta ∧ diffLog K q ≤ 2 * (log q.val + u.P ^ 110)

structure Pole (B : Arena E u K) (Z : Set Pt) (b : Pt) : Prop where
  mem : b ∈ Defined E K
  tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  add : ∀ z ∈ Z, B.Avoid (b+z)

def Wide (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes), p ∉ S → u.P ≤ log p.val → log p.val ≤ 2*u.P →
  ∀ {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)],
    (∀ i, Source E S u p (L i)) →
  ∀ Z : Set Pt, Z.Finite → (∀ z ∈ Z, z ∈ Algebraic E) →
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
      (B : Arena E u K) (b : Pt),
      B.p = p ∧ Centered B ∧ Pole B Z b ∧ ∀ i, Ready B (L i)

attribute [local instance] pads

variable {S : Finset Nat.Primes}


set_option maxHeartbeats 4000000 in
private lemma starter_exc (E : Geo) (S : Finset Nat.Primes) :
    ∀ᶠ u in large, ∀ q ∈ S, ∀ e : Pad q, localDiff (starter E) e ≤ u.L * √u.L := by
  rw [eventually_all_finset]
  intro q _
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (log q.val + log (finrank ℚ (starter E))))] with u hu e
  exact (Pads.localDiff_bound ..).trans (hu.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                       let qq2 : ℝ := Nat.cast u.t
                                                       let qq3 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq2
                                                       let qq4 := log (Nat.cast (Param.r u))
                                                       have qq5 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                                                       have qq15 := fun (qq6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq7 : HeckeWeil.Money.scale 10000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _
                                                         (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq6 :); have qq10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                         (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq7 :); have qq14 := (fun (qq8 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                         have qq12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                         (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq11 qq8 :); have qq13 := (HeckeWeil.Money.stepTT _ _ _ qq9 (HeckeWeil.Money.stepTT _ _ _ qq10 qq12) :);
                                                         (HeckeWeil.Money.crash _ qq13 :) :); (HeckeWeil.Money.refuteLt _ _ qq14 :)
                                                       have qq16 := HeckeWeil.Money.protectCut _ qq15 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                       have qq17 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                         (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16
                                                       have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have qq19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have qq20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq19
                                                       have qq21 := HeckeWeil.Money.NormLemma.tr _ _ _ qq20 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have qq22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq21
                                                       have qq23 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq22) (HeckeWeil.Money.NormLemma.rr qq2)
                                                       have qq24 := HeckeWeil.Money.Translate.yes _ _ qq23 (Param.t_big u)
                                                       have qq25 := HeckeWeil.Money.DB.mulPP _ _ qq17 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq24)
                                                       let qq27 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq2)
                                                       have qq30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq27) _ (HeckeWeil.Money.payLeaf 0 1 qq3)
                                                       have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq30
                                                       have qq32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq3) _ (HeckeWeil.Money.payLeaf 1 1 qq27)
                                                       have qq33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq4) _ qq32
                                                       have qq38 := fun (qq26 : qq27 = qq3) (qq28 : qq27 ≤ qq4) => have qq34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq31 qq33 (HeckeWeil.Money.flipEq _ _ qq26) :); have qq37 := (fun
                                                         (qq29 : qq4 < qq3) => have qq35 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq27 qq4 qq33 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4
                                                         (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq28) (@HeckeWeil.Money.payLt 0 _ _ _ qq4 qq3 (@HeckeWeil.Money.payLeft 1 _ _ _ qq4 (@HeckeWeil.Money.payLeaf 1 1 qq4)) qq31 qq29) :);
                                                         (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq34 qq35) :) :); (HeckeWeil.Money.refuteLt _ _ qq37 :)
                                                       have qq39 := HeckeWeil.Money.NormLemma.ticomm qq2 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq40 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have qq41 := HeckeWeil.Money.DB.rpPos _ qq2 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                       have qq42 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
                                                       have qq43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq2)
                                                       have qq44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq43
                                                       have qq45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq44
                                                       have qq46 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq42 qq45) (Param.r_eq u)
                                                       have qq47 := HeckeWeil.Money.DB.logPosLe _ _ qq41 (HeckeWeil.Money.flipEq _ _ qq46)
                                                       have qq48 := HeckeWeil.Money.protectCut _ qq38 (HeckeWeil.Money.DB.rpLog _ _ _ qq39 qq40) qq47
                                                       have qq49 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq3) _ _ _ (HeckeWeil.Money.Bridge.right qq4) qq25 qq48
                                                       let qq51 := HeckeWeil.Money.NormLemma.qp 99 0 * qq4
                                                       let qq52 := HeckeWeil.Money.scale 1 qq51
                                                       let qq53 := HeckeWeil.Money.scale 100 qq4
                                                       let qq54 := √qq51
                                                       let qq55 := qq54 * qq4
                                                       let qq56 := HeckeWeil.Money.NormLemma.qp 99 0 * qq55
                                                       let qq57 := HeckeWeil.Money.scale 1 qq56
                                                       let qq58 := HeckeWeil.Money.scale 100 qq55
                                                       let qq64 := log qq2
                                                       have qq78 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                       have qq79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq78
                                                       have qq80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) _ qq79
                                                       let qq81 := log qq4
                                                       let qq82 := HeckeWeil.Money.scale 81920000 qq81
                                                       let qq83 := log qq51
                                                       let qq84 := HeckeWeil.Money.scale 81920000 qq83
                                                       let qq85 := qq82 + qq84
                                                       let qq86 := log qq54
                                                       let qq87 := HeckeWeil.Money.scale 81920000 qq86
                                                       let qq88 := HeckeWeil.Money.scale 81920000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq87
                                                       let qq89 := qq85 + qq88
                                                       let qq90 := HeckeWeil.Money.scale 81920000 (log qq55)
                                                       let qq91 := log qq56
                                                       let qq92 := qq90 + HeckeWeil.Money.scale 81920000 qq91
                                                       let qq93 := log qq3
                                                       let qq94 := HeckeWeil.Money.scale 40960000 qq93
                                                       let qq95 := HeckeWeil.Money.scale 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq94
                                                       let qq96 := qq92 + qq95
                                                       let qq97 := HeckeWeil.Money.scale 40960000 qq64
                                                       let qq98 := qq97 + HeckeWeil.Money.scale 40960000 (log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                       let qq99 := qq96 + qq98
                                                       have qq100 := HeckeWeil.Money.payLeft _ _ _ qq99 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq80)
                                                       let qq101 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) + qq89
                                                       let qq102 := qq101 + qq99
                                                       let qq103 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) + qq89
                                                       have qq104 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq102 (qq103 + qq99) 1 qq100
                                                       have qq105 := HeckeWeil.Money.payLeaf 40960000 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                       have qq106 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq105
                                                       have qq107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) _ qq106
                                                       have qq108 := HeckeWeil.Money.payLeft _ _ _ qq99 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq107)
                                                       have qq109 := HeckeWeil.Money.payScale 40960000 1 qq102
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 81920000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) + qq89 + qq99)
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq108
                                                       have qq111 := HeckeWeil.Money.payLeaf 40960000 40960000 (log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                       have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payRight _ _ _ qq97 _ qq111)
                                                       have qq113 := HeckeWeil.Money.payRight _ _ _ qq101 _ (HeckeWeil.Money.payRight _ _ _ qq96 _ qq112)
                                                       have qq115 := HeckeWeil.Money.payLeaf 81920000 81920000 (log 1)
                                                       have qq116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq115
                                                       have qq117 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq116
                                                       let qq118 := qq97 + HeckeWeil.Money.scale 81920000 (log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                       have qq119 := HeckeWeil.Money.payLeft _ _ _ (qq96 + (qq118 + (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq117)
                                                       have qq121 := HeckeWeil.Money.payLeaf 0 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                       have qq122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq121
                                                       have qq123 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq122)
                                                       let qq124 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (log 1)) + qq89
                                                       let qq125 := qq96 + (qq118 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                       have qq126 := HeckeWeil.Money.payScale 40960000 1 (qq124 + qq125) (qq124 + (qq96 + (qq118 + (HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         (HeckeWeil.Money.payRight _ _ _ qq124 _ qq123)
                                                       have qq127 := HeckeWeil.Money.payLeaf 0 40960000 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                       have qq128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq127
                                                       have qq129 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq128)
                                                       have qq130 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq126 (HeckeWeil.Money.payRight _ _ _ qq124 _ qq129)
                                                       have qq131 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (log 1))) _ (@HeckeWeil.Money.payRight 40960000 qq88 _ qq85 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq87 _
                                                         (@HeckeWeil.Money.payLeaf 81920000 40960000 _)))
                                                       have qq134 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (log 1)) _ qq134
                                                       have qq136 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq135
                                                       let qq137 := HeckeWeil.Money.scale 122880000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq87
                                                       let qq138 := qq85 + qq137
                                                       have qq139 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq138 _ qq136)
                                                       let qq140 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq138
                                                       have qq141 := HeckeWeil.Money.payScale 40960000 2 (qq140 + qq125)
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq138 + qq125) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq139
                                                       have qq142 := HeckeWeil.Money.payLeaf 122880000 40960000 (log 1)
                                                       have qq143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq142
                                                       have qq144 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq143
                                                       have qq145 := HeckeWeil.Money.payLeft _ _ _ qq125 _ (HeckeWeil.Money.payLeft _ _ _ qq138 _ qq144)
                                                       have qq146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq127
                                                       have qq147 := HeckeWeil.Money.payRight _ _ _ qq96 _ (HeckeWeil.Money.payRight _ _ _ qq118 _ qq146)
                                                       have qq149 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (@HeckeWeil.Money.payLeft 40960000 _ qq85 qq137 qq83
                                                         (@HeckeWeil.Money.payRight 40960000 _ qq84 qq82 qq83 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq83)))
                                                       let qq150 := qq118 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                       let qq151 := qq96 + qq150
                                                       have qq152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 81920000 81920000 qq86)
                                                       let qq153 := qq82 + HeckeWeil.Money.scale 40960000 qq83
                                                       have qq154 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (HeckeWeil.Money.payRight _ _ _ qq153 _ qq152)
                                                       let qq155 := HeckeWeil.Money.scale 163840000 qq86
                                                       let qq156 := HeckeWeil.Money.scale 122880000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq155
                                                       have qq157 := HeckeWeil.Money.payScale 40960000 2
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + (qq153 + qq137) + qq151)
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + (qq153 + qq156) + qq151) qq86 (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq154)
                                                       have qq161 := HeckeWeil.Money.payRight _ _ _ qq82 _ (HeckeWeil.Money.payLeaf 0 40960000 qq83)
                                                       have qq162 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq156 _ qq161)
                                                       have qq163 := HeckeWeil.Money.payLeaf 122880000 40960000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                       let qq164 := HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq155
                                                       let qq165 := HeckeWeil.Money.scale 0 qq83
                                                       have qq166 := HeckeWeil.Money.payRight 40960000 qq156 qq164 (qq82 + qq165) (log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payLeft _ _ _ qq155 _ qq163)
                                                       have qq167 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ qq166
                                                       have qq168 := HeckeWeil.Money.payLeft _ _ _ qq165 _ (HeckeWeil.Money.payLeaf 81920000 40960000 qq81)
                                                       have qq169 := HeckeWeil.Money.payLeft 40960000 (qq82 + qq165) (HeckeWeil.Money.scale 122880000 qq81 + qq165) qq164 qq81 qq168
                                                       have qq170 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ qq169
                                                       have qq171 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq167) (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq170)
                                                       have qq175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 81920000 81920000 qq86)
                                                       let qq176 := HeckeWeil.Money.scale 40960000 qq81 + qq165
                                                       have qq177 := HeckeWeil.Money.payRight 81920000 (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq87) qq164 qq176 qq86 qq175
                                                       have qq178 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ qq177
                                                       have qq179 := HeckeWeil.Money.payLeft _ _ _ qq165 _ (HeckeWeil.Money.payLeaf 40960000 81920000 qq81)
                                                       have qq180 := HeckeWeil.Money.payLeft 81920000 qq176 (HeckeWeil.Money.scale 122880000 qq81 + qq165) qq164 qq81 qq179
                                                       have qq181 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ qq180
                                                       have qq182 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq178) (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq181)
                                                       have qq183 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (@HeckeWeil.Money.payLeft 81920000 qq92 _ qq95 _ (@HeckeWeil.Money.payLeft 81920000 qq90 _ _ _
                                                         (@HeckeWeil.Money.payLeaf 81920000 81920000 _)))
                                                       have qq184 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + (qq176 + (HeckeWeil.Money.scale 163840000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 99 0)) + qq87))) _ qq183
                                                       have qq190 := fun (qq186 : 0 < qq51) => have qq189 := (fun (qq187 : qq4 ≤ 0) => have qq188 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq187 :);
                                                         (HeckeWeil.Money.absurdLe _ _ qq188 qq186 :) :); (HeckeWeil.Money.refuteLe _ _ qq189 :)
                                                       have qq195 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (@HeckeWeil.Money.payRight 81920000 qq88 _ qq176 _ (@HeckeWeil.Money.payLeft 81920000 _ _ qq87 _
                                                         (@HeckeWeil.Money.payLeaf 81920000 81920000 _)))
                                                       have qq196 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq195) qq184
                                                       have qq197 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (@HeckeWeil.Money.payLeft 81920000 qq92 _ qq95 qq91 (@HeckeWeil.Money.payRight 81920000 _ _ qq90 qq91
                                                         (@HeckeWeil.Money.payLeaf 81920000 81920000 qq91)))
                                                       let qq198 := qq176 + qq88
                                                       let qq199 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198
                                                       have qq201 := HeckeWeil.Money.payLeaf 0 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                       let qq202 := qq90 + HeckeWeil.Money.scale 163840000 qq91
                                                       have qq203 := HeckeWeil.Money.payRight _ _ _ qq202 _ (HeckeWeil.Money.payLeft _ _ _ qq94 _ qq201)
                                                       let qq204 := HeckeWeil.Money.scale 0 qq64 + HeckeWeil.Money.scale 81920000 (log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                       let qq205 := qq204 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                       have qq206 := HeckeWeil.Money.payRight _ _ _ qq199 _ (HeckeWeil.Money.payLeft _ _ _ qq205 _ qq203)
                                                       have qq207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq64)
                                                       have qq208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq207
                                                       have qq209 := HeckeWeil.Money.payRight _ _ _ (qq202 + qq95) _ qq208
                                                       have qq210 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq206 (HeckeWeil.Money.payRight _ _ _ qq199 _ qq209)
                                                       have qq211 := HeckeWeil.Money.payRight 40960000 qq94 (HeckeWeil.Money.scale 81920000 qq93) (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) qq93
                                                         (HeckeWeil.Money.payLeaf 40960000 40960000 qq93)
                                                       have qq212 := HeckeWeil.Money.payLeft _ _ _ qq205 _ (HeckeWeil.Money.payRight _ _ _ qq202 _ qq211)
                                                       have qq216 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                                                       have qq217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq216
                                                       have qq218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) _ qq217
                                                       let qq219 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 qq93
                                                       let qq220 := qq202 + qq219
                                                       let qq221 := qq220 + qq205
                                                       have qq222 := HeckeWeil.Money.payLeft _ _ _ qq221 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq218)
                                                       let qq223 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198 + qq221
                                                       have qq224 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 qq223 (qq199 + qq221) 1 qq222
                                                       have qq225 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (log 1)) _ qq225
                                                       have qq227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq226
                                                       have qq228 := HeckeWeil.Money.payLeft _ _ _ qq221 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq227)
                                                       let qq229 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198 + qq221
                                                       have qq230 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 qq223 qq229 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) qq228
                                                       have qq232 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (log 1)) _ qq232
                                                       have qq234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq233
                                                       have qq235 := HeckeWeil.Money.payLeft _ _ _ qq221 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq234)
                                                       let qq236 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198 + qq221
                                                       have qq237 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 qq236 qq229 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) qq235
                                                       have qq238 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                                                       have qq239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq238
                                                       have qq240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) _ qq239
                                                       have qq241 := HeckeWeil.Money.payLeft _ _ _ qq221 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq240)
                                                       let qq242 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198 + qq221
                                                       have qq243 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 qq236 qq242 1 qq241
                                                       have qq246 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have qq247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (log 1)) _ qq246
                                                       have qq248 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq247
                                                       have qq249 := HeckeWeil.Money.payLeft _ _ _ qq221 _ (HeckeWeil.Money.payLeft _ _ _ qq198 _ qq248)
                                                       let qq250 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1)) + qq198
                                                       let qq251 := qq250 + qq221
                                                       have qq252 := HeckeWeil.Money.payScale 10000 19021 qq251 qq242 (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq249
                                                       have qq253 := HeckeWeil.Money.payRight _ _ _ qq250 _ (@HeckeWeil.Money.payRight 40960000 qq205 _ qq220 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq204 _
                                                         (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ qq121)))
                                                       have qq254 := HeckeWeil.Money.payScale 10000 4096 qq251 (qq250 + (qq220 + (qq204 + (HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (log (HeckeWeil.Money.NormLemma.qp 24 0)) qq253
                                                       have qq256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq64) _ qq111
                                                       have qq257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq256
                                                       have qq258 := HeckeWeil.Money.payRight _ _ _ qq250 _ (HeckeWeil.Money.payRight _ _ _ qq220 _ qq257)
                                                       have qq259 := HeckeWeil.Money.payRight _ _ _ qq250 _ (@HeckeWeil.Money.payRight 40960000 _ qq98 qq220 qq64 (@HeckeWeil.Money.payLeft 40960000 _ _ _ qq64
                                                         (@HeckeWeil.Money.payLeft 40960000 _ qq97 _ qq64 (HeckeWeil.Money.payLeaf 0 40960000 qq64))))
                                                       have qq261 := HeckeWeil.Money.payLeft _ _ _ qq219 _ (@HeckeWeil.Money.payRight 81920000 _ _ qq90 qq91 (@HeckeWeil.Money.payLeaf 81920000 81920000 qq91))
                                                       have qq262 := HeckeWeil.Money.payRight _ _ _ qq250 _ (HeckeWeil.Money.payLeft _ _ _ qq98 _ qq261)
                                                       have qq263 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (@HeckeWeil.Money.payLeft 81920000 qq176 _ qq88 qq83
                                                         (@HeckeWeil.Money.payRight 81920000 qq165 qq84 _ qq83 (@HeckeWeil.Money.payLeaf 0 81920000 qq83)))
                                                       have qq264 := HeckeWeil.Money.payLeft _ _ _ (qq92 + qq219 + qq98) _ qq263
                                                       have qq267 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (log 1))) _ (@HeckeWeil.Money.payLeft 40960000 _ qq85 qq88 qq81
                                                         (@HeckeWeil.Money.payLeft 40960000 _ qq82 qq84 qq81 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq81)))
                                                       let qq268 := qq92 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq94) + qq98
                                                       have qq270 := HeckeWeil.Money.payLeaf 81920000 40960000 (log 1)
                                                       have qq271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq270
                                                       have qq272 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq271
                                                       have qq273 := HeckeWeil.Money.payLeft _ _ _ qq268 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq272)
                                                       have qq274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (log 1)) _ qq134
                                                       have qq275 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq274
                                                       have qq276 := HeckeWeil.Money.payLeft _ _ _ qq268 _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq275)
                                                       have qq277 := HeckeWeil.Money.payScale 40960000 2
                                                         (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (log 1)) + qq89 + qq268) (qq103 + qq268) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq276
                                                       have qq278 := HeckeWeil.Money.payRight _ _ _ qq103 _ (@HeckeWeil.Money.payLeft 40960000 _ qq96 qq98 _ (@HeckeWeil.Money.payRight 40960000 _ qq95 qq92 _
                                                         (HeckeWeil.Money.payLeft _ _ _ qq94 _ qq201)))
                                                       have qq284 := fun (qq50 : qq52 = qq53 → qq57 = qq58 → qq27 = qq3 → qq56 < qq51 → 0 < qq55 → qq4 ≤ qq27 → 0 < qq3) (qq59 : log 1 ≤ HeckeWeil.Money.scale 2 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq60 : qq3 ≤ qq4) (qq61 : qq4 ≤ qq27) (qq62 : qq27 = qq3) (qq63 : log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq64) (qq65 : HeckeWeil.Money.scale 19021 (log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq66 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2
                                                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (qq67 : log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log
                                                         (HeckeWeil.Money.NormLemma.qp 3 0)) (qq68 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                         (qq69 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq70 : log 1 = 0) (qq71 : qq56 < qq51) (qq72 : log (rexp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         (qq73 : HeckeWeil.Money.scale 1
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                         (qq74 : qq57 = qq58) (qq75 : 0 ≤ qq54) (qq76 : qq52 = qq53) => have qq110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq104 qq109 (@HeckeWeil.Money.flipEq _ _ qq73) :);
                                                         have qq114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq108 qq113 (@HeckeWeil.Money.flipEq _ _ qq72) :); have qq120 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                         (@HeckeWeil.Money.payZero 81920000 _) qq119 (HeckeWeil.Money.flipEq _ _ qq70) :); have qq132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq130 (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq131)
                                                         (@HeckeWeil.Money.flipEq _ _ qq67) :); have qq133 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq110 qq114) (HeckeWeil.Money.stepLL _ _ _ qq120 qq132) :);
                                                         have qq148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq141 qq145) (HeckeWeil.Money.payRight _ _ _ qq140 _ qq147)
                                                         (@HeckeWeil.Money.flipEq _ _ qq66) :); have qq231 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq224 qq230 qq69 :); have qq244 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq237 qq243 qq68 :);
                                                         have qq255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq252 qq254 qq65 :); have qq260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq258 qq259 qq63 :);
                                                         have qq279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq273 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq277 qq278) qq59 :); have qq283 := (fun (qq77 : 0 ≤ qq4) =>
                                                         have qq158 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 qq4) qq77 :); have qq159 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq158) :);
                                                         have qq160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq149) qq157 qq159 :); have qq172 := (HeckeWeil.Money.DB.Same.nn
                                                         (HeckeWeil.Money.DB.scaleSame 99 0 qq55) (HeckeWeil.Money.DB.mulNN _ _ qq75 qq77) :); have qq173 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ qq172 qq71) :);
                                                         have qq174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq151 _ qq162) qq171 (HeckeWeil.Money.weakenEq _ _ qq173) :); have qq185 := (HeckeWeil.Money.DB.sqrtP _
                                                         (HeckeWeil.Money.stepLT _ _ _ qq172 qq71) :); have qq191 := (HeckeWeil.Money.protectCut _ qq190 (HeckeWeil.Money.stepLT _ _ _ qq172 qq71) :);
                                                         have qq192 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq185 qq191) :); have qq193 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq182 qq184
                                                         (HeckeWeil.Money.flipEq _ _ qq192) :); have qq194 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq148 qq160) (HeckeWeil.Money.stepLL _ _ _ qq174 qq193) :);
                                                         have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq196 (HeckeWeil.Money.payRight _ _ _ qq199 _ qq197) (@HeckeWeil.Money.flipEq qq91 _ (@HeckeWeil.Money.DB.mulLogP _ qq55
                                                         (@HeckeWeil.Money.DB.Same.pos qq55 qq56 (HeckeWeil.Money.DB.scaleSame 99 0 qq55) (HeckeWeil.Money.DB.mulPP _ _ qq185 qq191)))) :); have qq213 := (qq50 qq76 qq74 qq62 qq71
                                                         (HeckeWeil.Money.DB.mulPP _ _ qq185 qq191) qq61 :); have qq214 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq213) :);
                                                         have qq215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq210 (HeckeWeil.Money.payRight _ _ _ qq199 _ qq212) qq214 :); have qq245 := (HeckeWeil.Money.stepLT _ _ _
                                                         (HeckeWeil.Money.stepLL _ _ _ qq200 qq215) (HeckeWeil.Money.stepTT _ _ _ qq231 qq244) :); have qq265 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq55)
                                                         (HeckeWeil.Money.DB.mulPP _ _ qq185 qq191) :); have qq266 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq262 qq264 (HeckeWeil.Money.DB.logPosLt _ _ qq265 qq71) :);
                                                         have qq269 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ _ qq93 (@HeckeWeil.Money.payLeft 40960000 _ _ qq98 qq93
                                                         (@HeckeWeil.Money.payRight 40960000 _ qq219 qq92 qq93 qq211))) (HeckeWeil.Money.payLeft _ _ _ qq268 _ qq267) (@HeckeWeil.Money.Bridge.cmpLe _ qq3 qq93
                                                         (HeckeWeil.Money.Bridge.right qq3) _ qq4 qq81 (HeckeWeil.Money.Bridge.right qq4) qq213 qq60) :); have qq280 := (HeckeWeil.Money.stepTL _ _ _ qq266
                                                         (HeckeWeil.Money.stepLL _ _ _ qq269 qq279) :); have qq281 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq255 qq260) qq280 :);
                                                         have qq282 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq133 qq194) (HeckeWeil.Money.stepTT _ _ _ qq245 qq281) :); (HeckeWeil.Money.crash _ qq282 :) :);
                                                         (HeckeWeil.Money.refuteLe _ _ qq283 :)
                                                       let qq292 := HeckeWeil.Money.scale 100 qq3
                                                       let qq293 := qq292 + HeckeWeil.Money.scale 100 qq27
                                                       let qq294 := qq57 + qq293
                                                       have qq295 := HeckeWeil.Money.payLeft _ _ _ qq294 _ (@HeckeWeil.Money.payRight 1 _ _ qq53 qq51 (@HeckeWeil.Money.payLeft 1 _ qq52 qq58 qq51 (@HeckeWeil.Money.payLeaf 0 1 qq51)))
                                                       let qq296 := HeckeWeil.Money.scale 0 qq51
                                                       let qq297 := qq296 + qq58
                                                       let qq298 := qq53 + qq297 + qq294
                                                       let qq299 := qq52 + qq58
                                                       let qq300 := qq53 + qq299
                                                       have qq301 := HeckeWeil.Money.payScale 1 1 qq298 (qq300 + qq294) qq51 qq295
                                                       let qq302 := HeckeWeil.Money.scale 200 qq4
                                                       let qq303 := qq302 + qq297 + qq294
                                                       have qq304 := HeckeWeil.Money.payScale 1 100 qq298 qq303 qq4 (@HeckeWeil.Money.payLeft 100 _ _ qq294 qq4 (@HeckeWeil.Money.payLeft 100 qq53 _ qq297 qq4
                                                         (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                       have qq306 := HeckeWeil.Money.payLeft _ _ _ qq294 _ (@HeckeWeil.Money.payRight 100 _ qq297 qq302 qq55 (@HeckeWeil.Money.payRight 100 _ qq58 qq296 qq55
                                                         (@HeckeWeil.Money.payLeaf 0 100 qq55)))
                                                       let qq307 := HeckeWeil.Money.scale 0 qq55
                                                       let qq308 := qq302 + (qq296 + qq307)
                                                       let qq309 := qq308 + qq294
                                                       have qq310 := HeckeWeil.Money.payScale 1 100 qq309 qq303 qq55 qq306
                                                       let qq311 := HeckeWeil.Money.scale 2 qq56
                                                       have qq312 := HeckeWeil.Money.payScale 1 1 qq309 (qq308 + (qq311 + qq293)) qq56 (@HeckeWeil.Money.payRight 1 qq294 _ qq308 qq56 (@HeckeWeil.Money.payLeft 1 qq57 _ qq293 qq56
                                                         (@HeckeWeil.Money.payLeaf 1 1 qq56)))
                                                       have qq314 := HeckeWeil.Money.payRight _ _ _ qq292 _ (HeckeWeil.Money.payLeaf 0 100 qq27)
                                                       have qq315 := HeckeWeil.Money.payRight _ _ _ qq308 _ (HeckeWeil.Money.payRight _ _ _ qq311 _ qq314)
                                                       let qq316 := HeckeWeil.Money.scale 0 qq27
                                                       have qq317 := HeckeWeil.Money.payLeft _ _ _ qq316 _ (HeckeWeil.Money.payLeaf 100 100 qq3)
                                                       have qq318 := HeckeWeil.Money.payRight _ _ _ qq308 _ (HeckeWeil.Money.payRight _ _ _ qq311 _ qq317)
                                                       have qq321 := HeckeWeil.Money.payLeft _ _ _ qq307 _ (HeckeWeil.Money.payLeaf 0 1 qq51)
                                                       have qq322 := HeckeWeil.Money.payRight 1 (qq296 + qq307) (qq52 + qq307) qq302 qq51 qq321
                                                       let qq323 := qq57 + (HeckeWeil.Money.scale 200 qq3 + qq316)
                                                       have qq325 := HeckeWeil.Money.payLeft _ _ _ qq323 _ (@HeckeWeil.Money.payRight 100 _ qq299 qq302 qq55 (@HeckeWeil.Money.payRight 100 qq307 qq58 qq52 qq55
                                                         (@HeckeWeil.Money.payLeaf 0 100 qq55)))
                                                       have qq332 := fun (qq285 : qq52 = qq53) (qq286 : qq57 = qq58) (qq287 : qq27 = qq3) (qq288 : qq56 < qq51) (qq289 : 0 < qq55) (qq290 : qq4 ≤ qq27) =>
                                                         have qq305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq301 qq304 (HeckeWeil.Money.weakenEq _ _ qq285) :); have qq313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq310 qq312
                                                         (HeckeWeil.Money.flipEq _ _ qq286) :); have qq319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq315 qq318 (HeckeWeil.Money.weakenEq _ _ qq287) :);
                                                         have qq320 := (HeckeWeil.Money.stepLL _ _ _ qq305 (HeckeWeil.Money.stepLL _ _ _ qq313 qq319) :); have qq324 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                         (@HeckeWeil.Money.payRight 1 _ _ qq308 qq56 (@HeckeWeil.Money.payLeft 1 qq57 qq311 _ qq56 (@HeckeWeil.Money.payLeaf 1 1 qq56))) (HeckeWeil.Money.payLeft _ _ _ qq323 _ qq322) qq288 :);
                                                         have qq326 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) qq325 qq289 :); have qq327 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                         (@HeckeWeil.Money.payLeft 100 qq300 _ _ qq4 (@HeckeWeil.Money.payLeft 100 qq53 qq302 qq299 qq4 (@HeckeWeil.Money.payLeaf 100 100 qq4)))
                                                         (@HeckeWeil.Money.payRight 100 _ qq294 qq300 qq27 (@HeckeWeil.Money.payRight 100 _ qq293 qq57 qq27 qq314)) qq290 :); have qq331 := (fun (qq291 : qq3 ≤ 0) =>
                                                         have qq328 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq3 _ (@HeckeWeil.Money.payRight 100 _ qq323 _ qq3 (@HeckeWeil.Money.payRight 100 _ _ qq57 qq3 qq317))
                                                         (@HeckeWeil.Money.payZero 100 _) qq291) qq327 :); have qq329 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq324 qq326) qq328 :); (HeckeWeil.Money.crash _
                                                         (HeckeWeil.Money.stepLT _ _ _ qq320 qq329) :) :); (HeckeWeil.Money.refuteLe _ _ qq331 :)
                                                       have qq333 := HeckeWeil.Money.stepTL _ _ _ qq41 (HeckeWeil.Money.flipEq _ _ qq46)
                                                       have qq334 := HeckeWeil.Money.DB.logPosLe _ _ qq333 (HeckeWeil.Money.weakenEq _ _ qq46)
                                                       have qq335 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                       have qq336 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                       have qq337 := HeckeWeil.Money.NormLemma.ticomm qq4 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                       have qq338 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ qq51 _ qq54 (HeckeWeil.Money.NormLemma.tr _ _ _ qq336 qq337) (@HeckeWeil.Money.NormLemma.co _ _ qq51
                                                         (HeckeWeil.Money.NormLemma.tr _ _ _ qq336 qq337))) (@HeckeWeil.Money.NormLemma.tr _ _ qq56 (@HeckeWeil.Money.NormLemma.tiass _ qq4 qq54) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq55
                                                         (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm qq4 qq54)))
                                                       have qq339 := HeckeWeil.Money.Translate.r_le (Param.L u) (Param.L u * √(Param.L u)) _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq336 qq337) qq338
                                                       have qq341 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                       have qq344 := fun (qq1 : ¬Param.L u ≤ Param.L u * √(Param.L u)) => have qq340 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq339 qq1) :);
                                                         have qq342 := (HeckeWeil.Money.protectCut _ qq284 (HeckeWeil.Money.protectCut _ qq332) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                                                         (HeckeWeil.Money.Bridge.dyadic _ _ _ qq5 2) HeckeWeil.Money.DB.onePos qq16) qq48 qq334 (HeckeWeil.Money.DB.rpLog _ _ _ qq39 qq40) (@HeckeWeil.Money.DB.logPosLe _ qq2
                                                         (@exp_pos _) qq24) qq335 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                         (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one qq340 (@log_exp _) qq341
                                                         (HeckeWeil.Money.DB.mulScale 99 0 qq55) (sqrt_nonneg qq51) (HeckeWeil.Money.DB.mulScale 99 0 qq4) :); (HeckeWeil.Money.badPair _ _ qq49 (HeckeWeil.Money.relax _ _ qq342) :)
                                                       exact Classical.byContradiction qq344)))

set_option maxHeartbeats 4000000 in
private lemma room (S : Finset Nat.Primes) :
    ∀ᶠ u in large, ∑ q ∈ S, (2*(u.L * √u.L) + 2 * fee S q) ≤ u.L ^ 2 := by
  (set_option maxRecDepth 20000 in set_option backward.isDefEq.respectTransparency false in
   let q1 := Nat.cast (R := ℝ) (Finset.card S)
   have q2 := Tendsto.eventually Param.tendsto_L (@eventually_ge_atTop ℝ instPreorder (q1 ^ 4 :))
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q46 := HeckeWeil.Money.payLeaf 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q47 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q46
   have q52 := HeckeWeil.Money.payLeaf 1638400 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q53 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q52
   have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q53
   have q58 := HeckeWeil.Money.payLeaf 1638400 1638400 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q68 := HeckeWeil.Money.payLeaf 0 1638400 (log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q68
   have q74 := HeckeWeil.Money.payLeaf 0 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q74
   have q78 := HeckeWeil.Money.payLeaf 1638400 1638400 (log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q84 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 3276800 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q84
   have q86 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q85
   have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q74
   have q106 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q116 := fun (q107 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q108 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q110 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q107 :); have q111 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
     (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q108 :);
     have q115 := (fun (q109 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q113 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q112 q109 :); have q114 := (HeckeWeil.Money.stepTT _ _ _ q110 (HeckeWeil.Money.stepTT _ _ _ q111 q113) :); (HeckeWeil.Money.crash _ q114 :) :); (HeckeWeil.Money.refuteLt _ _ q115 :)
   have q117 := HeckeWeil.Money.protectCut _ q116 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q118 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q106 2) HeckeWeil.Money.DB.onePos q117
   have q119 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q120 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q121 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q120
   have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ q121 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q123 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q122
   have q153 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q168 := HeckeWeil.Money.payLeaf 0 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1
   have q169 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q168
   have q173 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q173
   have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q174
   have q180 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041378070000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q180
   have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q181
   have q186 := HeckeWeil.Money.payLeaf 0 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1
   have q187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q186
   have q192 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000 7608400 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q192
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q193
   have q201 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q213 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000 3276800 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q213
   have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q214
   have q219 := HeckeWeil.Money.payLeaf 0 1638400 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q230 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800 1638400 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q230
   have q232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q231
   let q334 := log (q1 ^ 4)
   let q338 := log q1
   have q419 := HeckeWeil.Money.payLeaf 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000 1638400 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q419
   have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1) _ q420
   have q528 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q334)
   have q529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q528
   have q532 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q533 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q532
   let q535 := HeckeWeil.Money.scale 81920000 q334 + HeckeWeil.Money.scale 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q536 := HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0)) + q535
   have q542 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1) _ q542
   have q550 := HeckeWeil.Money.payLeaf 245760000 81920000 (log 1)
   let q562 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 199 0)) + q535
   have q564 := HeckeWeil.Money.payLeaf 204800000 163840000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q565 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q564
   have q570 := HeckeWeil.Money.payLeaf 163840000 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0))
   have q571 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q570
   have q572 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 368640000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q571
   have q576 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047795240000 491520000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q580 := HeckeWeil.Money.payLeaf 327680000 163840000 (log 1)
   have q585 := HeckeWeil.Money.payLeaf 163840000 204800000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q586 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q585
   have q592 := HeckeWeil.Money.payLeaf 0 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q593 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q592
   have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 368640000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q593
   have q604 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000 409600000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q611 := HeckeWeil.Money.payLeaf 286720000 204800000 (log 1)
   have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q593
   have q649 := HeckeWeil.Money.payLeaf 0 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0))
   have q656 := HeckeWeil.Money.payLeaf 204800000 204800000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q673 := HeckeWeil.Money.payLeaf 0 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q334) _ q673
   have q675 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q674
   have q687 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1
   have q688 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q687
   have q695 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047057960000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q700 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047739690000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047195430000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q706 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1
   have q707 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q706
   have q713 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047549480000 190210000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q720 := HeckeWeil.Money.payLeaf 163840000 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q721 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q720
   have q729 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q334)
   have q730 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0))) _ q729
   let q733 := HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0)) + (HeckeWeil.Money.scale 40960000 q334 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q752 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047549480000 163840000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q759 := HeckeWeil.Money.payLeaf 245760000 40960000 (log 1)
   have q764 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047713320000 81920000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q802 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q1) (HeckeWeil.Money.NormLemma.qp_nat 3)
   have q803 := HeckeWeil.Money.NormLemma.tr _ _ _ q802 (HeckeWeil.Money.NormLemma.rpnat q1 3)
   have q804 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q1 4) q803
   have q807 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q1)
   have q811 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q821 : (∀ (q3 : Param), q1 ^ 4 ≤ Param.L q3 → ∑ q ∈ S, 2 * fee S q ≤ Param.L q3 → ∑ x ∈ S, (2 * (Param.L q3 * √(Param.L q3)) + 2 * fee S x) ≤ Param.L q3 ^ 2 :) := fun (q3 : Param) (q4 : (q1 ^ 4 ≤ Param.L q3 :))
     (q5 : ∑ q ∈ S, 2 * fee S q ≤ Param.L q3) => have q7 := (@Finset.sum_add_distrib Nat.Primes ℝ S instAddCommMonoid (fun q => 2 * (Param.L q3 * √(Param.L q3))) (fun q => 2 * fee S q) :); have q8 := (@congrArg _ Prop _ _ (fun _a =>
     _a ≤ Param.L q3 ^ 2 :) q7 :); have q9 := (@Finset.sum_const Nat.Primes ℝ S instAddCommMonoid (2 * (Param.L q3 * √(Param.L q3))) :); have q10 := (@congrArg _ Prop _ _ (fun _a => _a + ∑ x ∈ S, 2 * fee S x ≤ Param.L q3 ^ 2 :) q9 :);
     have q11 := (@nsmul_eq_mul ℝ semiring.toNonAssocSemiring (Finset.card S) (2 * (Param.L q3 * √(Param.L q3))) :); have q12 := (@congrArg _ Prop _ _ (fun _a => _a + ∑ x ∈ S, 2 * fee S x ≤ Param.L q3 ^ 2 :) q11 :); let q14 := (Nat.cast
     (R := ℝ) (Finset.card S) * (2 * (Param.L q3 * √(Param.L q3))) + Param.L q3 :); let q15 := (log (Nat.cast (R := ℝ) (Param.r q3)) :); let q16 := (log q15 :); let q17 := (HeckeWeil.Money.scale 1638400 q16 :);
     let q18 := (HeckeWeil.Money.scale 3276800 (log 1) + q17 :); let q19 := (HeckeWeil.Money.NormLemma.qp 99 0 * q15 :); let q20 := (log q19 :); have q21 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 3276800 q20) :); have q22 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q18 _ q21) :); let q23 := (q19 ^ 2 :); let q24 := (log q23 :); let q25 := (HeckeWeil.Money.scale 1638400 q24 :); let q26 := (Nat.cast (R := ℝ) q3.t :);
     let q27 := (log (HeckeWeil.Money.NormLemma.qp 1 0) * q26 :); let q28 := (log q27 :); let q29 := (HeckeWeil.Money.scale 1638400 q28 :); let q30 := (HeckeWeil.Money.scale 1638400 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q29 :);
     let q31 := (log q26 :); let q32 := (HeckeWeil.Money.scale 1638400 q31 + HeckeWeil.Money.scale 1638400 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))) :); let q33 := (q25 + q30 + q32 :); let q34 := (HeckeWeil.Money.scale 0 q20 :);
     let q35 := (q34 + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 99 0)) :); let q36 := (q18 + q35 :);
     let q37 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36 :); let q38 := (q18 + (HeckeWeil.Money.scale 3276800 q20 + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 99 0))) :);
     let q39 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q38 :); have q40 := (HeckeWeil.Money.payScale 1638400 2 (q37 + q33) (q39 + q33) q20 (HeckeWeil.Money.payLeft _ _ _ q33 _ q22) :); have q41 := (HeckeWeil.Money.payRight _ _ _ q37 _
     (@HeckeWeil.Money.payLeft 1638400 _ _ q32 q24 (@HeckeWeil.Money.payLeft 1638400 q25 _ q30 q24 (@HeckeWeil.Money.payLeaf 1638400 1638400 q24))) :); have q42 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q40 q41 (@HeckeWeil.Money.flipEq q24 _
     (@HeckeWeil.Money.DB.powLog q19 2)) :); let q43 := (HeckeWeil.Money.scale 3276800 q24 :); let q44 := (q43 + q30 :); let q45 := (q44 + q32 :); have q48 := (HeckeWeil.Money.payLeft _ _ _ q45 _
     (HeckeWeil.Money.payLeft _ _ _ q36 _ q47) :); let q49 := (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36 :); let q50 := (q49 + q45 :); have q51 := (HeckeWeil.Money.payScale 1638400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q50
     (q37 + q45) 1 q48 :); have q55 := (HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q54) :); have q56 := (HeckeWeil.Money.payScale 1638400 1 q50
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 3276800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36 + q45) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q55 :);
     have q57 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q56 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) :);
     have q59 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1638400 q31) _ q58 :); have q60 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q59 :); have q61 := (HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q60) :);
     have q62 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q55 q61 (@HeckeWeil.Money.flipEq _ _ (@log_exp _)) :); have q63 := (HeckeWeil.Money.stepLL _ _ _ q42 (HeckeWeil.Money.stepLL _ _ _ q57 q62) :); have q64 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 3276800 q18 _ q35 _ (@HeckeWeil.Money.payLeft 3276800 _ _ q17 _ (@HeckeWeil.Money.payLeaf 3276800 3276800 _))) :);
     let q65 := (HeckeWeil.Money.scale 1638400 q31 + HeckeWeil.Money.scale 3276800 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :);
     have q66 := (HeckeWeil.Money.payLeft _ _ _ (q44 + (q65 + (HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q64 :);
     have q67 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3276800 _) q66 (HeckeWeil.Money.flipEq _ _ log_one) :); have q70 := (HeckeWeil.Money.payRight _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q69) :);
     let q71 := (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 6553600 (log 1) + q17 + q35) :); let q72 := (q44 + (q65 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) :); have q73 := (HeckeWeil.Money.payScale 1638400 1 (q71 + q72) (q71 + (q44 + (q65 + (HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (log
     (HeckeWeil.Money.NormLemma.qp 3 0)))))) (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q71 _ q70) :); have q76 := (HeckeWeil.Money.payRight _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q75) :);
     have q77 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q73 (HeckeWeil.Money.payRight _ _ _ q71 _ q76) :); have q79 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6553600 (log 1) + q17) _
     (HeckeWeil.Money.payRight _ _ _ q34 _ q78) :); have q80 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q79 :); have q81 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q77 (HeckeWeil.Money.payLeft _ _ _ q72 _ q80) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)) :);
     let q82 := (HeckeWeil.Money.scale 4915200 (log 1) + q17 :); let q83 := (q82 + (q34 + HeckeWeil.Money.scale 3276800 (log (HeckeWeil.Money.NormLemma.qp 99 0))) :); have q87 := (HeckeWeil.Money.payLeft _ _ _ q72 _
     (HeckeWeil.Money.payLeft _ _ _ q83 _ q86) :); let q88 := (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 :); have q89 := (HeckeWeil.Money.payScale 1638400 2 (q88 + q72)
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 + q72) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q87 :); have q90 := (HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 4915200 1638400 (log 1)) :);
     have q91 := (HeckeWeil.Money.payLeft _ _ _ (q34 + HeckeWeil.Money.scale 3276800 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q90 :); have q92 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q91 :); have q93 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q89 (HeckeWeil.Money.payLeft _ _ _ q72 _ q92) :); have q95 := (HeckeWeil.Money.payRight _ _ _ q44 _
     (HeckeWeil.Money.payRight _ _ _ q65 _ q94) :); have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q93 (HeckeWeil.Money.payRight _ _ _ q88 _ q95) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)) :);
     let q97 := (HeckeWeil.Money.scale 0 q31 + HeckeWeil.Money.scale 3276800 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :);
     let q98 := (q97 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))) :); have q99 := (HeckeWeil.Money.payLeft _ _ _ q98 _
     (@HeckeWeil.Money.payRight 1638400 _ q30 q43 _ (@HeckeWeil.Money.payLeft 1638400 _ _ q29 _ (@HeckeWeil.Money.payLeaf 0 1638400 _))) :); have q100 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 1638400 q31) :); have q101 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q100 :); have q102 := (HeckeWeil.Money.payRight _ _ _ q88 _
     (HeckeWeil.Money.payRight _ _ _ q44 _ q101) :); have q103 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q88 _ q99) q102 :); have q104 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1638400 1638400 q28) :); have q105 := (HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q104) :);
     have q124 := (HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q123) (HeckeWeil.Money.NormLemma.rr q26) :); have q125 := (HeckeWeil.Money.Translate.yes _ _ q124 (Param.t_big q3) :);
     have q126 := (HeckeWeil.Money.DB.mulPP _ _ q118 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q125) :); have q127 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q126) :);
     have q128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q103 (HeckeWeil.Money.payRight _ _ _ q88 _ q105) q127 :); have q129 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q67 q81) (HeckeWeil.Money.stepLL _ _ _ q96 q128) :);
     have q130 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (log 1)) _ (HeckeWeil.Money.payLeaf 0 1638400 q16) :); have q131 := (HeckeWeil.Money.payLeft _ _ _ (q34 + HeckeWeil.Money.scale 3276800 (log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q130 :); have q132 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q131 :); let q133 := (q43 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 3276800 q28) :); let q134 := (q133 + q98 :);
     have q135 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1638400 _ _ _ _ (@HeckeWeil.Money.payRight 1638400 _ _ _ _ (@HeckeWeil.Money.payRight 1638400 q35 _ _ _ (HeckeWeil.Money.payRight _ _ _ q34 _ q78))))
     (HeckeWeil.Money.payLeft _ _ _ q134 _ q132) :); have q136 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1638400 q20) :);
     have q137 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (log 1) + HeckeWeil.Money.scale 0 q16) _ q136 :); have q138 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q137 :); let q140 := (log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q26) :); have q143 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q140) _ (HeckeWeil.Money.payLeaf 0 1 q27) :);
     have q144 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q143 :); have q145 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 1 1 q140) :);
     have q146 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q145 :); have q151 := (fun (q139 : q140 = q27) (q141 : q140 ≤ q15) => have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q146
     (HeckeWeil.Money.flipEq _ _ q139) :); have q150 := (fun (q142 : q15 < q27) => have q148 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q140 q15 q146 (@HeckeWeil.Money.payLeft 1 _ _ _ q15
     (@HeckeWeil.Money.payLeaf 1 1 q15)) q141) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q27 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q144 q142) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q147 q148) :) :); (HeckeWeil.Money.refuteLt _ _ q150 :) :); have q152 := (HeckeWeil.Money.NormLemma.ticomm q26 (log (HeckeWeil.Money.NormLemma.qp 1 0)) :); have q154 := (HeckeWeil.Money.DB.rpPos _ q26
     (HeckeWeil.Money.NormLemma.qp_pos 1 0) :); have q155 := (HeckeWeil.Money.NormLemma.rr (Nat.cast (R := ℝ) (Param.r q3)) :); have q156 := (HeckeWeil.Money.Translate.rpowN (Nat.cast (R := ℝ) 2) q3.t :);
     have q157 := (HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q26) :); have q158 := (HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 q3.t)
     (HeckeWeil.Money.NormLemma.tr _ _ _ q156 q157) :); have q159 := (HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q155 q158) (Param.r_eq q3) :); have q160 := (HeckeWeil.Money.DB.logPosLe _ _ q154
     (HeckeWeil.Money.flipEq _ _ q159) :); have q161 := (HeckeWeil.Money.protectCut _ q151 (HeckeWeil.Money.DB.rpLog _ _ _ q152 q153) q160 :); have q162 := (HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q27) _ _ _
     (HeckeWeil.Money.Bridge.right q15) q126 q161 :); have q163 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q15) q162 :); have q164 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q163) :);
     have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q135 (HeckeWeil.Money.payLeft _ _ _ q134 _ q138) q164 :); let q166 := (HeckeWeil.Money.scale 1638400 q20 + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 99 0)) :);
     let q167 := (HeckeWeil.Money.scale 4915200 (log 1) + HeckeWeil.Money.scale 0 q16 + q166 :); have q170 := (HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q169) :);
     let q171 := (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q134 :); have q172 := (HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 6931 q171
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q134) 1 q170 :); have q176 := (HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q175) :);
     let q177 := (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 327680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082769718400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q134 :); have q178 := (HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138404 10000 q171 q177 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q176 :); have q179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q172 q178 HeckeWeil.Money.LogConst.lower :); have q183 := (HeckeWeil.Money.payLeft _ _ _ q134 _
     (HeckeWeil.Money.payLeft _ _ _ q167 _ q182) :); let q184 := (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q134 :); have q185 := (HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 10000 q184 q177 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q183 :); have q188 := (HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q187) :);
     let q189 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041391648400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 + q134 :); have q190 := (HeckeWeil.Money.payScale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137807 6932 q184 q189 1 q188 :);
     have q191 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q185 q190 HeckeWeil.Money.LogConst.upper :); have q195 := (HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q167 _ q194) :);
     let q196 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167 :); let q197 := (q196 + q134 :); have q198 := (HeckeWeil.Money.payScale 400 19021 q197 q189 (log (HeckeWeil.Money.NormLemma.qp 1 0)) q195 :);
     have q199 := (HeckeWeil.Money.payRight _ _ _ q196 _ (@HeckeWeil.Money.payRight 1638400 q98 _ q133 _ (@HeckeWeil.Money.payRight 1638400 _ _ q97 _ (@HeckeWeil.Money.payLeft 1638400 _ _ _ _ q68))) :);
     have q200 := (HeckeWeil.Money.payScale 400 4096 q197 (q196 + (q133 + (q97 + (HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))) (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) q199 :); have q202 := (HeckeWeil.Money.stepTL _ _ _ q191 (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q200 q201) :); have q203 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q165 q179) q202 :); have q204 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q31) _ q58 :); have q205 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q204 :); have q206 := (HeckeWeil.Money.payRight _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q205) :);
     have q207 := (HeckeWeil.Money.payRight _ _ _ q196 _ (@HeckeWeil.Money.payRight 1638400 _ q32 q133 q31 (@HeckeWeil.Money.payLeft 1638400 _ _ _ q31 (@HeckeWeil.Money.payLeft 1638400 _ _ _ q31
     (HeckeWeil.Money.payLeaf 0 1638400 q31)))) :); have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q207 (@HeckeWeil.Money.DB.logPosLe _ q26 (@exp_pos _) q125) :); have q209 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payLeaf 3276800 1638400 (log 1)) :); have q210 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q209) :); let q211 := (q133 + q32 :); let q212 := (HeckeWeil.Money.scale 3276800 (log 1) + HeckeWeil.Money.scale 0 q16 + q166 :);
     have q216 := (HeckeWeil.Money.payLeft _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q215) :);
     let q217 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q212 :); have q218 := (HeckeWeil.Money.payScale 1638400 2
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q212 + q211) (q217 + q211) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q216 :); have q220 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 q28) _ q219 :);
     have q221 := (HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q220) :); have q222 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q218 (HeckeWeil.Money.payRight _ _ _ q217 _ q221) :);
     have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q210) q222 (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
     (HeckeWeil.Money.Bridge.dyadic _ _ _ q106 2) HeckeWeil.Money.DB.onePos q117) :); have q224 := (HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payLeft 1638400 q44 _ q32 q28 (@HeckeWeil.Money.payRight 1638400 q30 _ q43 q28
     (@HeckeWeil.Money.payRight 1638400 q29 _ _ q28 (HeckeWeil.Money.payLeaf 1638400 1638400 q28)))) :); have q225 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 1638400 _ q18 q166 q16 (@HeckeWeil.Money.payRight 1638400 _ q17 _ q16 (HeckeWeil.Money.payLeaf 0 1638400 q16))) :);
     have q226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 (HeckeWeil.Money.payLeft _ _ _ q45 _ q225) (@HeckeWeil.Money.Bridge.cmpLe _ q27 q28 (HeckeWeil.Money.Bridge.right q27) _ q15 q16 (HeckeWeil.Money.Bridge.right q15) q126 q161) :);
     let q227 := (q18 + q166 :); let q228 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041387316800
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q227 :); have q229 := (HeckeWeil.Money.payRight _ _ _ q228 _ (@HeckeWeil.Money.payLeft 1638400 _ q44 q32 q24 (@HeckeWeil.Money.payLeft 1638400 q25 q43 q30 q24
     (@HeckeWeil.Money.payLeaf 1638400 1638400 q24))) :); have q233 := (HeckeWeil.Money.payLeft _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q227 _ q232) :); have q234 := (HeckeWeil.Money.payScale 1638400 1 (q228 + q33)
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q227 + q33) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q233 :); have q235 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041388955200
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1638400 q166 _ q18 q20 (@HeckeWeil.Money.payLeft 1638400 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1638400 1638400 q20))) :);
     have q236 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q234 (HeckeWeil.Money.payLeft _ _ _ q33 _ q235) :); let q238 := (HeckeWeil.Money.scale 100 q15 :); let q240 := (√q19 :); let q241 := (q15 * q1 :); let q242 := (q240 * q241 :);
     let q243 := (HeckeWeil.Money.NormLemma.qp 199 0 * q242 :); let q244 := (HeckeWeil.Money.scale 1 q243 :); let q245 := (HeckeWeil.Money.scale 200 q242 :); let q247 := (q243 + q19 :); let q254 := (HeckeWeil.Money.scale 2 q19 :);
     let q255 := (HeckeWeil.Money.scale 1 q247 :); let q256 := (HeckeWeil.Money.scale 1 q23 :); let q257 := (HeckeWeil.Money.scale 100 q140 :); let q258 := (HeckeWeil.Money.scale 100 q27 + q257 :); let q259 := (q255 + q256 + q258 :);
     have q260 := (HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeaf 0 100 q15) :); let q261 := (q245 + q244 :); have q262 := (HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q261 _ q260) :);
     let q263 := (HeckeWeil.Money.scale 0 q15 :); let q264 := (q263 + q254 + q261 + q259 :); let q265 := (q238 + q254 :); have q266 := (HeckeWeil.Money.payScale 1 100 q264 (q265 + q261 + q259) q15 q262 :);
     have q267 := (HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payLeft 1 _ _ q261 q19 (@HeckeWeil.Money.payRight 1 q254 _ q263 q19 (@HeckeWeil.Money.payLeaf 2 1 q19))) :); let q268 := (q263 + HeckeWeil.Money.scale 3 q19 :);
     let q269 := (q268 + q261 + q259 :); have q271 := (HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payRight 1 _ q261 q268 q243 (@HeckeWeil.Money.payRight 1 _ q244 q245 q243 (@HeckeWeil.Money.payLeaf 0 1 q243))) :);
     let q272 := (HeckeWeil.Money.scale 0 q243 :); let q273 := (q268 + (q245 + q272) + q259 :); have q274 := (HeckeWeil.Money.payLeft _ _ _ q259 _ (@HeckeWeil.Money.payRight 200 _ _ q268 q242 (@HeckeWeil.Money.payLeft 200 q245 _ q272 q242
     (@HeckeWeil.Money.payLeaf 200 200 q242))) :); let q275 := (HeckeWeil.Money.scale 400 q242 :); let q276 := (q268 + (q275 + q272) :); have q277 := (HeckeWeil.Money.payScale 1 200 q273 (q276 + q259) q242 q274 :);
     have q279 := (HeckeWeil.Money.payRight _ _ _ q276 _ (@HeckeWeil.Money.payLeft 1 _ _ q258 q247 (@HeckeWeil.Money.payLeft 1 _ q255 q256 q247 (@HeckeWeil.Money.payLeaf 0 1 q247))) :);
     let q280 := (HeckeWeil.Money.scale 0 q247 + q256 + q258 :); have q281 := (HeckeWeil.Money.payLeft _ _ _ q280 _ (@HeckeWeil.Money.payRight 1 _ _ q268 q243 (@HeckeWeil.Money.payRight 1 q272 q244 q275 q243
     (@HeckeWeil.Money.payLeaf 0 1 q243))) :); let q282 := (q275 + q244 :); have q283 := (HeckeWeil.Money.payLeft _ _ _ q282 _ (@HeckeWeil.Money.payRight 1 _ _ q263 q19 (@HeckeWeil.Money.payLeaf 3 1 q19)) :);
     have q284 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q281 (HeckeWeil.Money.payLeft _ _ _ q280 _ q283) :); let q286 := (HeckeWeil.Money.scale 4 q19 :); let q287 := (q263 + q286 + q282 :); have q288 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 0 q247 + q256) _ (@HeckeWeil.Money.payLeft 100 _ _ q257 q27 (@HeckeWeil.Money.payLeaf 0 100 q27)) :); have q289 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q27) _
     (HeckeWeil.Money.payLeaf 100 100 q140) :); have q290 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q247 + q256) _ q289 :); have q293 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q247) _
     (HeckeWeil.Money.payLeaf 0 1 q23) :); have q294 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + HeckeWeil.Money.scale 200 q140) _ q293 :); let q295 := (HeckeWeil.Money.scale 0 q23 :);
     have q296 := (HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeaf 0 1 q247) :); have q297 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q27 + HeckeWeil.Money.scale 200 q140) _ q296 :);
     let q299 := (q255 + q295 :); have q300 := (HeckeWeil.Money.payRight _ _ _ q287 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q289) :); have q301 := (HeckeWeil.Money.payLeft _ _ _ (q299 + (HeckeWeil.Money.scale 0 q27 + q257)) _
     (@HeckeWeil.Money.payLeft 100 _ _ q282 q15 (@HeckeWeil.Money.payLeft 100 q263 q238 q286 q15 (HeckeWeil.Money.payLeaf 0 100 q15))) :); let q303 := (q238 + q286 + q282 :); have q304 := (HeckeWeil.Money.payRight _ _ _ q303 _
     (@HeckeWeil.Money.payRight 100 _ q258 q299 q27 (@HeckeWeil.Money.payLeft 100 _ _ q257 q27 (@HeckeWeil.Money.payLeaf 0 100 q27))) :); let q306 := (q299 + q258 :); have q307 := (HeckeWeil.Money.payLeft _ _ _ q306 _
     (@HeckeWeil.Money.payLeft 2 q265 _ q282 q19 (@HeckeWeil.Money.payRight 2 q254 q286 q238 q19 (@HeckeWeil.Money.payLeaf 2 2 q19))) :); let q308 := (q265 + q282 :); have q309 := (HeckeWeil.Money.payScale 1 2 (q308 + q306)
     (q303 + q306) q19 q307 :); have q310 := (HeckeWeil.Money.payRight _ _ _ q308 _ (@HeckeWeil.Money.payLeft 1 q299 _ q258 q23 (@HeckeWeil.Money.payRight 1 q295 q256 q255 q23 (HeckeWeil.Money.payLeaf 0 1 q23))) :);
     have q311 := (HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeaf 200 200 q242) :); have q312 := (HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q265 _ q311) :); have q318 := (fun
     (q237 : HeckeWeil.Money.scale 1 q19 = q238) (q239 : q244 = q245) (q246 : q247 = q247) (q248 : q140 = q27) (q249 : q23 < q247) (q250 : q140 ≤ q15) (q251 : 0 < q27) (q252 : q242 ≤ 0) =>
     have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q266 (HeckeWeil.Money.payScale 1 1 q264 q269 q19 q267) (@HeckeWeil.Money.flipEq _ q238 q237) :); have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payScale 1 1 q273 q269 q243 q271) q277 (HeckeWeil.Money.weakenEq _ _ q239) :); have q285 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q284 (HeckeWeil.Money.weakenEq _ _ q246) :);
     have q291 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q287 _ q288) (HeckeWeil.Money.payRight _ _ _ q287 _ q290) (HeckeWeil.Money.flipEq _ _ q248) :); have q292 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q270 q278) (HeckeWeil.Money.stepLL _ _ _ q285 q291) :); have q298 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q287 _ q294) (HeckeWeil.Money.payRight _ _ _ q287 _ q297) q249 :);
     have q302 := (HeckeWeil.Money.stepTL _ _ _ q298 (HeckeWeil.Money.payLe _ _ _ _ _ _ q300 q301 q250) :); have q305 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q304 q251 :);
     have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q312 (@HeckeWeil.Money.payZero 200 _) q252 :); have q317 := (fun (q253 : q254 < q23) => have q314 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q309 q310 q253) q313 :); have q315 := (HeckeWeil.Money.stepTT _ _ _ q302 (HeckeWeil.Money.stepTT _ _ _ q305 q314) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q292 q315) :) :);
     (HeckeWeil.Money.refuteLt _ _ q317 :) :); have q319 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.qp_nat 99) :); have q320 := (HeckeWeil.Money.NormLemma.ticomm q15
     (HeckeWeil.Money.NormLemma.qp 99 0) :); have q321 := (HeckeWeil.Money.NormLemma.co sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320) :); have q322 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _
     (HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320) q321 :); have q323 := (HeckeWeil.Money.NormLemma.tr _ _ _ q322 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q15 q240) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q15 q240))) :); have q324 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q323 :);
     have q325 := (HeckeWeil.Money.NormLemma.tr _ _ _ q324 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr _))) :); have q326 := (HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q1) q325 :); have q327 := (HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q1 _)
     (@HeckeWeil.Money.NormLemma.tr _ _ q243 (@HeckeWeil.Money.NormLemma.tiass _ _ q1) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q242 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q240 q15 q1))) :);
     have q328 := (HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q326 q327) (HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320) :); have q329 := (HeckeWeil.Money.NormLemma.tr _ ((q15 * 100) ^ Nat.cast
     (R := ℝ) 2 :) _ (HeckeWeil.Money.Translate.rpowN (Param.L q3) 2) (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.co₂ _ _ q19 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320) (HeckeWeil.Money.NormLemma.qp_nat 1))
     (@HeckeWeil.Money.NormLemma.rpnat q19 1)) :); have q330 := (HeckeWeil.Money.Translate.r_le q14 _ _ _ q328 q329 :); let q335 := (log q243 :); let q336 := (log q242 :); let q337 := (log q241 :); let q339 := (log q240 :);
     let q340 := (HeckeWeil.Money.scale 2 q339 :); let q341 := (HeckeWeil.Money.scale 2 q20 :); let q342 := (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q335 :); let q344 := (HeckeWeil.Money.scale 2 q243 :);
     have q372 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4915200 (log 1) + HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payRight _ _ _ q34 _ q78) :); have q373 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q372 :); have q374 := (HeckeWeil.Money.payLeft _ _ _ (q44 + (q65 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q373 :); have q375 := (HeckeWeil.Money.payLeft _ _ _ (q44 + (q65 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q132 :); have q380 := (fun (q376 : 0 < q240) => have q379 := (fun (q377 : q19 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q377) q376 :);
     (HeckeWeil.Money.refuteLe _ _ q379 :) :); have q386 := (fun (q381 : 0 < q242) (q382 : 0 ≤ q241) => have q385 := (fun (q383 : q240 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q383 q382) q381 :);
     (HeckeWeil.Money.refuteLe _ _ q385 :) :); have q397 := (fun (q392 : 0 < q241) (q393 : 0 ≤ q1) => have q396 := (fun (q394 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q394 q393) q392 :);
     (HeckeWeil.Money.refuteLe _ _ q396 :) :); have q403 := (fun (q398 : 0 < q242) (q399 : 0 ≤ q240) => have q402 := (fun (q400 : q241 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q399 q400) q398 :);
     (HeckeWeil.Money.refuteLe _ _ q402 :) :); have q406 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167) _ q99 :); have q407 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167) _ (HeckeWeil.Money.payRight _ _ _ q44 _ q101) :); have q408 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113557504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q167) _ q105 :); let q414 := (q82 + q166 :);
     let q415 := (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041384040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q414 :); let q416 := (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q29 :); have q417 := (HeckeWeil.Money.payLeft _ _ _ q416 _
     (HeckeWeil.Money.payLeaf 1638400 1638400 q24) :); have q418 := (HeckeWeil.Money.payRight _ _ _ q415 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q417) :); let q422 := (q25 + q416 + q32 :); have q423 := (HeckeWeil.Money.payLeft _ _ _ q422 _
     (HeckeWeil.Money.payLeft _ _ _ q414 _ q421) :); have q424 := (HeckeWeil.Money.payScale 1638400 1 (q415 + q422)
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q414 + q422) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q423 :); have q425 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1638400 q166 _ q82 q20 (@HeckeWeil.Money.payLeft 1638400 _ _ _ q20 (@HeckeWeil.Money.payLeaf 1638400 1638400 q20))) :);
     have q426 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q424 (HeckeWeil.Money.payLeft _ _ _ q422 _ q425) :); have q432 := (fun (q427 : q342 < q24) (q428 : 0 < q23) => have q431 := (fun (q429 : q23 ≤ q344) => HeckeWeil.Money.absurdLe _ _
     (@HeckeWeil.Money.Bridge.cmpLe _ q23 q24 (HeckeWeil.Money.Bridge.right q23) _ q344 q342 (@HeckeWeil.Money.Bridge.dyadic _ q243 q335 (@HeckeWeil.Money.Bridge.right q243) 1) q428 q429) q427 :); (HeckeWeil.Money.refuteLe _ _ q431 :) :);
     have q438 := (fun (q433 : 0 < q241) (q434 : 0 ≤ q15) => have q437 := (fun (q435 : q1 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q434 q435) q433 :); (HeckeWeil.Money.refuteLe _ _ q437 :) :);
     have q446 := (HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeaf 3276800 1638400 (log 1)) :); have q447 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3276800 q20 + HeckeWeil.Money.scale 1638400 (log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q446 :); have q448 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q447 :); have q449 := (HeckeWeil.Money.payScale 1638400 2
     (HeckeWeil.Money.scale 113573888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028683278124 1 + (HeckeWeil.Money.scale 1638400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041385678400
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q38 + q422) (q39 + q422) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 3276800 _ q39 q422 _ (@HeckeWeil.Money.payLeft 3276800 _ _ q38 _
     (@HeckeWeil.Money.payRight 3276800 _ _ _ _ q85))) :); have q450 := (HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payLeft 1638400 _ _ q32 _ (@HeckeWeil.Money.payRight 1638400 q416 q30 q25 _
     (@HeckeWeil.Money.payLeft 1638400 _ _ q29 _ q219))) :); have q456 := (fun (q332 : q140 = q27 → 0 < q15 → q15 ≤ q140 → 0 < q27) (q333 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q28 ≤ q16 → q28 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31 → q334 ≤ q20 → q20 = log (HeckeWeil.Money.NormLemma.qp 99 0) + q16 → q335 = log
     (HeckeWeil.Money.NormLemma.qp 199 0) + q336 → q337 = q16 + q338 → q336 = q339 + q337 → q340 = q20 → log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q31 → HeckeWeil.Money.scale 19021 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 24 0)) → log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log
     (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 3 0) → log (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log (HeckeWeil.Money.NormLemma.qp 199 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 7 0) → HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) → log 1 = 0 → log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q334 = HeckeWeil.Money.scale 4 q338 → q24 = q341 → q342 < q24)
     (q343 : q247 = q247 → q23 < q247 → q344 < q23 → q23 ≤ q254) (q345 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q346 : q27 ≤ q15) (q347 : 0 ≤ q241)
     (q348 : q15 ≤ q140) (q349 : q140 = q27) (q350 : q340 = q20) (q351 : 0 ≤ q15) (q352 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q31) (q353 : HeckeWeil.Money.scale 19021 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 24 0))) (q354 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
     (q355 : log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 3 0)) (q356 : log (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q357 : log (HeckeWeil.Money.NormLemma.qp 199 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 7 0))
     (q358 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q359 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q360 : log 1 = 0) (q361 : (q1 ^ 4 ≤ q19 :)) (q362 : q23 < q247) (q363 : 0 ≤ q1) (q364 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q365 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q366 : q334 = HeckeWeil.Money.scale 4 q338) (q367 : q247 = q247) (q368 : 0 ≤ q240) (q369 : q24 = q341) => have q371 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1638400 _ _ _ q341 q24 q40 q41
     (@HeckeWeil.Money.flipEq q24 q341 q369)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1638400 _ q50 _ _ _ q51 q56 (@HeckeWeil.Money.flipEq _ _ q365)) (@HeckeWeil.Money.payLe 1638400 _ q50 _ _ _ q55 q61
     (@HeckeWeil.Money.flipEq _ _ q364))) :); have q451 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q422 _ q448) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q449 q450) q345 :); have q455 := (fun (q370 : 0 < q242) =>
     have q387 := (HeckeWeil.Money.protectCut _ q380 (HeckeWeil.Money.protectCut _ q386 q370 q347) :); have q388 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q387) :); have q389 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q374 q375) (@HeckeWeil.Money.payLeft 1638400 _ _ _ q20 q138) q388 :); have q390 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1638400 _ _ _ _ _ q93
     (HeckeWeil.Money.payRight _ _ _ q88 _ q95) (@HeckeWeil.Money.flipEq _ _ q354)) q389 :); have q391 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 3276800 _ _ _ _ _
     (@HeckeWeil.Money.payZero 3276800 _) q66 (@HeckeWeil.Money.flipEq _ _ q360)) (@HeckeWeil.Money.payLe 1638400 _ _ _ _ _ q77 (HeckeWeil.Money.payLeft _ _ _ q72 _ q80) (@HeckeWeil.Money.flipEq _ _ q355))) q390 :);
     have q404 := (HeckeWeil.Money.protectCut _ q397 (HeckeWeil.Money.protectCut _ q403 q370 q368) q363 :); have q405 := (HeckeWeil.Money.DB.mulLogP _ _ (q332 q349 q404 q348) :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q406 q407) q408 (HeckeWeil.Money.flipEq _ _ q405) :); have q410 := (HeckeWeil.Money.stepLT _ _ _ q409
     (@HeckeWeil.Money.payLt 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004138403 _ q171 q177 _ _ q172 q178 q359) :); have q411 := (HeckeWeil.Money.stepTT _ _ _ q410
     (@HeckeWeil.Money.stepTL q177 q189 _ (@HeckeWeil.Money.payLt 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004137806 q177 q184 q189 _ _ q185 q190 q358)
     (@HeckeWeil.Money.payLe 400 q189 q197 _ _ _ q198 q200 q353)) :); have q412 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1638400 _ q211 q196 q28 (@HeckeWeil.Money.payLeft 1638400 _ q133 q32 q28
     (HeckeWeil.Money.payRight _ _ _ q43 _ q104))) (@HeckeWeil.Money.payLeft 1638400 q196 _ _ q16 (@HeckeWeil.Money.payRight 1638400 q167 _ _ q16 (@HeckeWeil.Money.payLeft 1638400 _ q82 q166 q16 q130)))
     (@HeckeWeil.Money.Bridge.cmpLe _ q27 q28 (HeckeWeil.Money.Bridge.right q27) _ q15 q16 (HeckeWeil.Money.Bridge.right q15) (q332 q349 q404 q348) q346) :); have q413 := (HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 1638400 _ _ _ _ q31 q206 q207 q352) q412 :); have q439 := (HeckeWeil.Money.protectCut _ q438 (HeckeWeil.Money.protectCut _ q403 q370 q368) q351 :); have q440 := (HeckeWeil.Money.DB.logPosLe _ _
     (HeckeWeil.Money.DB.evenPos _ 4 q439) q361 :); have q441 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 199 0 q242) q370 :); have q442 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q403 q370 q368) :);
     have q443 := (q333 q345 (@HeckeWeil.Money.Bridge.cmpLe _ q27 q28 (HeckeWeil.Money.Bridge.right q27) _ q15 q16 (HeckeWeil.Money.Bridge.right q15) (q332 q349 q404 q348) q346) q405 q440 (HeckeWeil.Money.DB.mulLogP _ _ q387)
     (HeckeWeil.Money.DB.mulLogP _ _ q441) q442 (HeckeWeil.Money.DB.mulLogP _ _ q370) q350 q352 q353 q354 q355 q356 q357 q358 q359 q360 q364 q365 q366 q369 :); have q444 := (HeckeWeil.Money.protectCut _ q432 q443
     (HeckeWeil.Money.DB.evenPos _ 2 q387) :); have q445 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q23) _ q254 _ (@HeckeWeil.Money.Bridge.dyadic _ q19 q20 (@HeckeWeil.Money.Bridge.right q19) 1)
     (HeckeWeil.Money.DB.evenPos _ 2 q387) (q343 q367 q362 q444) :); have q452 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q426 q445) q451 :); have q453 := (HeckeWeil.Money.stepTL _ _ _ q411
     (HeckeWeil.Money.stepLL _ _ _ q413 q452) :); have q454 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q371 q391) q453 :); (HeckeWeil.Money.crash _ q454 :) :); (HeckeWeil.Money.refuteLt _ _ q455 :) :);
     have q461 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q140) :); have q462 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q461 :);
     have q463 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q140) _ (HeckeWeil.Money.payLeaf 1 1 q27) :); have q464 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q463 :); have q470 := (fun
     (q457 : q140 = q27) (q458 : 0 < q15) (q459 : q15 ≤ q140) => have q465 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q464 (HeckeWeil.Money.weakenEq _ _ q457) :); have q466 := (HeckeWeil.Money.stepLT _ _ _ q465
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q15 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q458) :); have q469 := (fun (q460 : q27 ≤ 0) => have q467 := (HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q27 _ (@HeckeWeil.Money.payRight 1 _ _ _ q27 q463) (@HeckeWeil.Money.payZero 1 _) q460) (@HeckeWeil.Money.payLe 1 _ _ _ q15 q140 (@HeckeWeil.Money.payLeft 1 _ _ _ q15
     (@HeckeWeil.Money.payLeaf 1 1 q15)) q462 q459) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q466 q467) :) :); (HeckeWeil.Money.refuteLe _ _ q469 :) :); let q494 := (HeckeWeil.Money.scale 204800000 q16 :);
     let q495 := (HeckeWeil.Money.scale 245760000 (log 1) + q494 :); let q496 := (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047795240000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q495 :); let q497 := (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q496 :); let q498 := (HeckeWeil.Money.scale 163840000 q339 :);
     let q499 := (HeckeWeil.Money.scale 163840000 q337 :); let q500 := (q498 + (q499 + HeckeWeil.Money.scale 163840000 q338) :); let q501 := (HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 163840000 q24 :); have q502 := (HeckeWeil.Money.payLeft _ _ _ q501 _ (HeckeWeil.Money.payLeaf 0 327680000 q20) :); have q503 := (HeckeWeil.Money.payRight _ _ _ q497 _
     (HeckeWeil.Money.payLeft _ _ _ q500 _ q502) :); let q504 := (HeckeWeil.Money.scale 163840000 q336 :); let q505 := (HeckeWeil.Money.scale 163840000 q335 :); let q506 := (q504 + q505 :);
     let q507 := (HeckeWeil.Money.scale 40960000 q28 :); let q508 := (HeckeWeil.Money.scale 40960000 q31 + HeckeWeil.Money.scale 40960000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :); let q509 := (q507 + q508 + (HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) :);
     let q510 := (q506 + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 199 0)) + (HeckeWeil.Money.scale 40960000 q334 + HeckeWeil.Money.scale 40960000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))) + q509 :);
     let q511 := (HeckeWeil.Money.scale 327680000 q20 :); let q512 := (q511 + q501 + q500 :); let q513 := (q497 + q512 :); have q514 := (HeckeWeil.Money.payScale 163840000 2 (q497 + (q34 + q501 + q500) + q510) (q513 + q510) q20
     (HeckeWeil.Money.payLeft _ _ _ q510 _ q503) :); have q515 := (HeckeWeil.Money.payLeft _ _ _ q500 _ (@HeckeWeil.Money.payRight 163840000 q501 _ q34 q24 (@HeckeWeil.Money.payRight 163840000 _ _ _ q24
     (@HeckeWeil.Money.payLeaf 163840000 163840000 q24))) :); have q516 := (HeckeWeil.Money.payLeft _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q497 _ q515) :); let q518 := (HeckeWeil.Money.scale 327680000 q24 :);
     let q519 := (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + q518 :); let q520 := (q34 + q519 :); have q521 := (HeckeWeil.Money.payRight _ _ _ q520 _ (@HeckeWeil.Money.payRight 163840000 _ _ q498 q338
     (@HeckeWeil.Money.payRight 163840000 _ _ q499 q338 (@HeckeWeil.Money.payLeaf 0 163840000 q338))) :); have q522 := (HeckeWeil.Money.payLeft _ _ _ q510 _ (HeckeWeil.Money.payRight _ _ _ q497 _ q521) :);
     let q523 := (q499 + HeckeWeil.Money.scale 0 q338 :); let q524 := (q498 + q523 :); let q525 := (q520 + q524 :); let q526 := (q497 + q525 :); have q527 := (HeckeWeil.Money.payScale 40960000 4 (q526 + q510)
     (q497 + (q520 + q500) + q510) q338 q522 :); have q530 := (HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q529) :); have q534 := (HeckeWeil.Money.payLeft _ _ _ q525 _
     (HeckeWeil.Money.payLeft _ _ _ q496 _ q533) :); let q537 := (q506 + q536 :); let q538 := (q537 + q509 :);
     let q539 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q496 + q525 :); let q540 := (q539 + q538 :);
     have q541 := (HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q540 (q526 + q538) 1 (HeckeWeil.Money.payLeft _ _ _ q538 _ q534) :);
     have q544 := (HeckeWeil.Money.payLeft _ _ _ q525 _ (HeckeWeil.Money.payLeft _ _ _ q496 _ q543) :); have q545 := (HeckeWeil.Money.payScale 40960000 1 q540
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q496 + q525 + q538)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q538 _ q544) :); have q547 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (@HeckeWeil.Money.payRight 40960000 q508 _ q507 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _))) :); have q548 := (HeckeWeil.Money.payRight _ _ _ q539 _
     (HeckeWeil.Money.payRight _ _ _ q537 _ q547) :); have q551 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047795240000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q550) :); have q552 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q551 :); let q553 := (q507 + (HeckeWeil.Money.scale 40960000 q31 + HeckeWeil.Money.scale 81920000
     (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) :); let q554 := (q553 + (HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) :);
     have q555 := (HeckeWeil.Money.payLeft _ _ _ (q537 + q554) _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q552) :); have q559 := (HeckeWeil.Money.payLeft _ _ _ q554 _ (@HeckeWeil.Money.payRight 163840000 _ q536 q506 _
     (@HeckeWeil.Money.payLeft 163840000 _ _ q535 _ (@HeckeWeil.Money.payLeaf 0 163840000 _))) :); let q560 := (HeckeWeil.Money.scale 327680000 (log 1) + q494 :);
     let q561 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047795240000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q560) + q525 :); let q563 := (q506 + q562 :); have q566 := (HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q565) :);
     let q567 := (q563 + (q553 + (HeckeWeil.Money.scale 368640000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 3 0))))) :); let q568 := (q561 + q567 :); have q569 := (HeckeWeil.Money.payScale 163840000 1 (q561 + (q563 + q554)) q568 (log (HeckeWeil.Money.NormLemma.qp 24 0))
     (HeckeWeil.Money.payRight _ _ _ q561 _ q566) :); have q573 := (HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q572) :); have q574 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q569
     (HeckeWeil.Money.payRight _ _ _ q561 _ q573) :); have q577 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q560 _ q576) :); have q578 := (HeckeWeil.Money.payLeft _ _ _ q567 _
     (HeckeWeil.Money.payLeft _ _ _ q525 _ q577) :); have q579 := (HeckeWeil.Money.payScale 163840000 3 q568
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999048286760000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q560) + q525 + q567) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q578 :); have q581 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999048286760000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q580) :);
     have q582 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q581 :); have q583 := (HeckeWeil.Money.payLeft _ _ _ q567 _
     (HeckeWeil.Money.payLeft _ _ _ q525 _ q582) :); have q587 := (HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q586) :);
     let q588 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999048286760000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 491520000 (log 1) + q494)) :); let q589 := (q588 + q525 :); let q590 := (q563 + (q553 + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))))) :);
     have q591 := (HeckeWeil.Money.payScale 204800000 1 (q589 + q590) (q589 + (q563 + (q553 + (HeckeWeil.Money.scale 368640000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q589 _ q587) :);
     have q595 := (HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q594) :); have q596 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q591 (HeckeWeil.Money.payRight _ _ _ q589 _ q595) :);
     have q597 := (HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 204800000 q519 _ q34 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q518 _ (@HeckeWeil.Money.payLeaf 204800000 204800000 _))) :);
     have q598 := (HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q597) :); let q601 := (HeckeWeil.Money.scale 409600000 (log (HeckeWeil.Money.NormLemma.qp 99 0)) + q518 :); let q602 := (q34 + q601 :);
     let q603 := (q602 + q524 :); let q605 := (HeckeWeil.Money.scale 286720000 (log 1) + q494 :); have q606 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q605 _ q604) :); have q607 := (HeckeWeil.Money.payLeft _ _ _ q590 _
     (HeckeWeil.Money.payLeft _ _ _ q603 _ q606) :); let q608 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q605) :); let q609 := (q608 + q603 :); have q610 := (HeckeWeil.Money.payScale 204800000 2 (q609 + q590)
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999048286760000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q605) + q603 + q590) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q607 :); have q612 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999048286760000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q611) :);
     have q613 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q612 :); have q614 := (HeckeWeil.Money.payLeft _ _ _ q590 _
     (HeckeWeil.Money.payLeft _ _ _ q603 _ q613) :); have q616 := (HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q615) :); have q618 := (HeckeWeil.Money.payRight _ _ _ q608 _
     (@HeckeWeil.Money.payRight 163840000 _ q524 q602 q339 (@HeckeWeil.Money.payLeft 163840000 _ q498 q523 q339 (@HeckeWeil.Money.payLeaf 0 163840000 q339))) :); let q619 := (q553 + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) :); let q620 := (q563 + q619 :);
     let q621 := (HeckeWeil.Money.scale 0 q339 + q523 :); have q622 := (HeckeWeil.Money.payScale 81920000 2 (q608 + (q602 + q621) + q620) (q609 + q620) q339 (HeckeWeil.Money.payLeft _ _ _ q620 _ q618) :);
     have q623 := (HeckeWeil.Money.payRight _ _ _ q608 _ (@HeckeWeil.Money.payLeft 81920000 q602 _ q621 q20 (@HeckeWeil.Money.payLeft 81920000 q34 _ q601 q20 (@HeckeWeil.Money.payLeaf 0 81920000 q20))) :);
     have q625 := (HeckeWeil.Money.payLeft _ _ _ q619 _ (@HeckeWeil.Money.payLeft 163840000 _ q506 q562 q336 (@HeckeWeil.Money.payLeft 163840000 _ q504 q505 q336 (@HeckeWeil.Money.payLeaf 0 163840000 q336))) :);
     let q626 := (HeckeWeil.Money.scale 81920000 q20 + q601 :); have q627 := (HeckeWeil.Money.payRight _ _ _ (q608 + (q626 + q621)) _ q625 :); have q628 := (HeckeWeil.Money.payRight _ _ _ q626 _
     (@HeckeWeil.Money.payLeft 163840000 _ q498 q523 q339 (@HeckeWeil.Money.payLeaf 0 163840000 q339)) :); let q629 := (HeckeWeil.Money.scale 0 q336 + q505 + q562 + q619 :); have q630 := (HeckeWeil.Money.payLeft _ _ _ q629 _
     (HeckeWeil.Money.payRight _ _ _ q608 _ q628) :); have q631 := (HeckeWeil.Money.payRight _ _ _ q626 _ (@HeckeWeil.Money.payRight 163840000 q523 _ q498 q337 (@HeckeWeil.Money.payLeft 163840000 q499 _ _ q337
     (@HeckeWeil.Money.payLeaf 163840000 163840000 q337))) :); have q632 := (HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payRight _ _ _ q608 _ q631) :); have q636 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000
     (log 1)) _ (HeckeWeil.Money.payLeaf 204800000 163840000 q16) :); have q637 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q636 :); have q638 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q637 :); have q639 := (HeckeWeil.Money.payLeft _ _ _ (q626 + q524) _ q638 :);
     have q640 := (HeckeWeil.Money.payRight _ _ _ q626 _ (@HeckeWeil.Money.payRight 163840000 q523 _ q498 q338 (@HeckeWeil.Money.payRight 163840000 _ _ q499 q338 (@HeckeWeil.Money.payLeaf 0 163840000 q338))) :);
     let q641 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 286720000 (log 1) + HeckeWeil.Money.scale 368640000 q16)) :); have q642 := (HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payRight _ _ _ q641 _ q640) :);
     have q643 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q639) q642 :); have q645 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q336) _ (HeckeWeil.Money.payLeaf 0 163840000 q335) :);
     have q646 := (HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q562 _ q645) :); let q647 := (q626 + q500 :); let q648 := (q641 + q647 :); have q650 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 0 q336 + HeckeWeil.Money.scale 0 q335) _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q649) :); have q651 := (HeckeWeil.Money.payRight _ _ _ q648 _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q650) :);
     have q652 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q335) _ (HeckeWeil.Money.payLeaf 0 163840000 q336) :); have q653 := (HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q652) :);
     have q654 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q651 (HeckeWeil.Money.payRight _ _ _ q648 _ q653) :); have q657 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q20) _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q656) :);
     let q658 := (HeckeWeil.Money.scale 286720000 (log 1) + HeckeWeil.Money.scale 163840000 q16 :);
     let q659 := (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q658 :);
     let q660 := (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q659 :); have q661 := (HeckeWeil.Money.payRight _ _ _ q660 _
     (HeckeWeil.Money.payLeft _ _ _ q500 _ q657) :); let q662 := (q504 + HeckeWeil.Money.scale 0 q335 :); let q663 := (q662 + q536 :); let q664 := (q663 + q619 :); have q665 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 286720000 (log 1)) _ (HeckeWeil.Money.payLeaf 163840000 204800000 q16) :); have q666 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047877160000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q665 :); have q667 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q666 :); have q668 := (HeckeWeil.Money.payLeft _ _ _ q664 _
     (HeckeWeil.Money.payLeft _ _ _ q647 _ q667) :); have q669 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q661) q668 :); have q670 := (HeckeWeil.Money.payRight _ _ _ q660 _
     (@HeckeWeil.Money.payLeft 204800000 _ _ q500 q20 (@HeckeWeil.Money.payLeft 204800000 _ _ q519 q20 (@HeckeWeil.Money.payLeaf 81920000 204800000 q20))) :); let q676 := (HeckeWeil.Money.scale 0 q31 + HeckeWeil.Money.scale 81920000 (log
     (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) :); have q677 := (HeckeWeil.Money.payLeft _ _ _
     (q507 + q676 + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q662 _ q675) :); let q678 := (HeckeWeil.Money.scale 286720000 q20 + q519 + q500 :); let q679 := (q660 + q678 :); have q680 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (@HeckeWeil.Money.payRight 40960000 q676 _ q507 q31 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q31 (@HeckeWeil.Money.payLeaf 0 40960000 q31))) :); have q681 := (HeckeWeil.Money.payRight _ _ _ q679 _
     (HeckeWeil.Money.payRight _ _ _ q663 _ q680) :); have q682 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q679 _ q677) q681 :); let q683 := (q662 + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 199 0)) + (HeckeWeil.Money.scale 81920000 q334 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))) :); have q684 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000
     (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (@HeckeWeil.Money.payLeft 40960000 q507 _ q676 q28 (@HeckeWeil.Money.payLeaf 40960000 40960000 q28)) :); have q685 := (HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payRight _ _ _ q683 _ q684) :);
     have q689 := (HeckeWeil.Money.payLeft _ _ _ q678 _ (HeckeWeil.Money.payLeft _ _ _ q659 _ q688) :); let q690 := (HeckeWeil.Money.scale 81920000 q28 :); let q691 := (q690 + q676 :);
     let q692 := (q683 + (q691 + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 3 0))))) :); let q693 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q659 + q678 + q692 :);
     have q694 := (HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999904705796 6931 q693 (q679 + q692) 1 (HeckeWeil.Money.payLeft _ _ _ q692 _ q689) :);
     have q696 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q695) :); have q697 := (HeckeWeil.Money.payLeft _ _ _ q692 _
     (HeckeWeil.Money.payLeft _ _ _ q678 _ q696) :); let q698 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998094935120000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q658) + q678 + q692 :); have q699 := (HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999904705796 10000 q693 q698 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q697 :); have q701 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q700) :); have q702 := (HeckeWeil.Money.payLeft _ _ _ q692 _
     (HeckeWeil.Money.payLeft _ _ _ q678 _ q701) :); let q703 := (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047739690000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q658 :); let q704 := (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q703 + q678 + q692 :);
     have q705 := (HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999904719543 10000 q704 q698 (log (HeckeWeil.Money.NormLemma.qp 1 0)) q702 :);
     have q708 := (HeckeWeil.Money.payLeft _ _ _ q678 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q707) :);
     let q709 := (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q703 + q678 + q692 :);
     have q710 := (HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999904719543 6932 q704 q709 1 (HeckeWeil.Money.payLeft _ _ _ q692 _ q708) :);
     have q714 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q713) :); have q715 := (HeckeWeil.Money.payLeft _ _ _ q692 _
     (HeckeWeil.Money.payLeft _ _ _ q678 _ q714) :); let q716 := (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047549480000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q658) :); let q717 := (q716 + q678 :); let q718 := (q717 + q692 :); have q719 := (HeckeWeil.Money.payScale 10000 19021 q718 q709 (log (HeckeWeil.Money.NormLemma.qp 1 0)) q715 :);
     have q722 := (HeckeWeil.Money.payRight _ _ _ q683 _ (HeckeWeil.Money.payRight _ _ _ q691 _ q721) :); have q723 := (HeckeWeil.Money.payScale 10000 4096 q718 (q717 + (q683 + (q691 + (HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (HeckeWeil.Money.NormLemma.qp 24 0))
     (HeckeWeil.Money.payRight _ _ _ q717 _ q722) :); have q724 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ q676 q690 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 40960000 40960000 _))) :); have q725 := (HeckeWeil.Money.payRight _ _ _ q717 _ (HeckeWeil.Money.payRight _ _ _ q683 _ q724) :); have q726 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
     (@HeckeWeil.Money.payRight 40960000 _ q508 q690 q31 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q31 (@HeckeWeil.Money.payLeaf 0 40960000 q31))) :); have q727 := (HeckeWeil.Money.payRight _ _ _ q717 _
     (HeckeWeil.Money.payRight _ _ _ q683 _ q726) :); let q728 := (q690 + q508 + (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log
     (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) :); have q731 := (HeckeWeil.Money.payLeft _ _ _ q728 _ (HeckeWeil.Money.payRight _ _ _ q662 _ q730) :);
     have q732 := (HeckeWeil.Money.payRight _ _ _ q716 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q500 q20 (@HeckeWeil.Money.payLeft 40960000 _ q511 q519 q20 (@HeckeWeil.Money.payLeaf 286720000 40960000 q20))) :); let q734 := (q662 + q733 :);
     have q735 := (HeckeWeil.Money.payLeft _ _ _ (q734 + q728) _ q732 :); have q739 := (HeckeWeil.Money.payLeft _ _ _ q508 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q28) :); have q740 := (HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 163840000 (log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 204800000 (log
     (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q739 :); let q741 := (q511 + q519 + q500 :); have q742 := (HeckeWeil.Money.payRight _ _ _ (q716 + q741) _ (HeckeWeil.Money.payRight _ _ _ q734 _ q740) :);
     have q743 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (log 1)) _ (HeckeWeil.Money.payLeaf 163840000 40960000 q16) :); have q744 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047549480000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q743 :); have q745 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q744 :); let q746 := (q734 + q509 :); have q747 := (HeckeWeil.Money.payLeft _ _ _ q746 _
     (HeckeWeil.Money.payLeft _ _ _ q741 _ q745) :); have q748 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 163840000 163840000 q24) :);
     have q749 := (HeckeWeil.Money.payLeft _ _ _ q500 _ (HeckeWeil.Money.payRight _ _ _ q511 _ q748) :);
     let q750 := (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047549480000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q605) :); have q751 := (HeckeWeil.Money.payLeft _ _ _ q746 _ (HeckeWeil.Money.payRight _ _ _ q750 _ q749) :); have q753 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q605 _ q752) :); have q754 := (HeckeWeil.Money.payLeft _ _ _ q746 _
     (HeckeWeil.Money.payLeft _ _ _ q512 _ q753) :); let q755 := (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047713320000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q605) + q512 :); have q756 := (HeckeWeil.Money.payScale 163840000 1 (q750 + q512 + q746) (q755 + q746) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q754 :);
     have q757 := (HeckeWeil.Money.payRight _ _ _ q755 _ (@HeckeWeil.Money.payLeft 163840000 q734 _ q509 q335 (@HeckeWeil.Money.payLeft 163840000 q662 q506 q733 q335 (@HeckeWeil.Money.payRight 163840000 _ q505 q504 q335
     (HeckeWeil.Money.payLeaf 0 163840000 q335)))) :); have q760 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047713320000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q759) :); have q761 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q760 :); let q762 := (q506 + q733 + q509 :); have q763 := (HeckeWeil.Money.payLeft _ _ _ q762 _
     (HeckeWeil.Money.payLeft _ _ _ q512 _ q761) :); have q765 := (HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q764) :); have q766 := (HeckeWeil.Money.payLeft _ _ _ q762 _
     (HeckeWeil.Money.payLeft _ _ _ q512 _ q765) :); have q767 := (HeckeWeil.Money.payScale 40960000 2
     (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999339515872076 1 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999047713320000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q495) + q512 + q762) (q513 + q762) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q766 :); have q768 := (HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payRight 40960000 q733 _ q506 _
     (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ q673))) :); have q769 := (HeckeWeil.Money.payPlus _ _ _ _ _ _ q767 (HeckeWeil.Money.payRight _ _ _ q513 _ q768) :); have q775 := (fun
     (q471 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q472 : q28 ≤ q16) (q473 : q28 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31) (q474 : q334 ≤ q20)
     (q475 : q20 = log (HeckeWeil.Money.NormLemma.qp 99 0) + q16) (q476 : q335 = log (HeckeWeil.Money.NormLemma.qp 199 0) + q336) (q477 : q337 = q16 + q338) (q478 : q336 = q339 + q337) (q479 : q340 = q20) (q480 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q31) (q481 : HeckeWeil.Money.scale 19021 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 24 0))) (q482 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
     (q483 : log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 3 0)) (q484 : log (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q485 : log (HeckeWeil.Money.NormLemma.qp 199 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 7 0))
     (q486 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q487 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q488 : log 1 = 0) (q489 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q490 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q491 : q334 = HeckeWeil.Money.scale 4 q338) (q492 : q24 = q341) => have q517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q514 q516 (HeckeWeil.Money.flipEq _ _ q492) :); have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q527
     (HeckeWeil.Money.payRight _ _ _ q526 _ q530) (HeckeWeil.Money.flipEq _ _ q491) :); have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q545 (@HeckeWeil.Money.flipEq _ _ q490) :); have q549 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q538 _ q544) q548 (@HeckeWeil.Money.flipEq _ _ q489) :); have q556 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q555 (HeckeWeil.Money.flipEq _ _ q488) :);
     have q557 := (HeckeWeil.Money.stepLL _ _ _ q546 (HeckeWeil.Money.stepLL _ _ _ q549 q556) :); have q558 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q517 q531) q557 :); have q575 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q561 _ q559) q574 (@HeckeWeil.Money.weakenEq _ _ q485) :); have q584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q561 _ q573) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q579 q583)
     (@HeckeWeil.Money.weakenEq _ _ q484) :); have q599 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q596 q598 (@HeckeWeil.Money.flipEq _ _ q483) :); have q600 := (HeckeWeil.Money.stepLL _ _ _ q575 (HeckeWeil.Money.stepLL _ _ _ q584 q599) :);
     have q617 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q610 q614) (HeckeWeil.Money.payRight _ _ _ q609 _ q616) (@HeckeWeil.Money.flipEq _ _ q482) :); have q624 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q622
     (HeckeWeil.Money.payLeft _ _ _ q620 _ q623) (HeckeWeil.Money.weakenEq _ _ q479) :); have q633 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q627 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q630 q632) (@HeckeWeil.Money.weakenEq q336 _ q478) :);
     have q634 := (HeckeWeil.Money.stepLL _ _ _ q617 (HeckeWeil.Money.stepLL _ _ _ q624 q633) :); have q635 := (HeckeWeil.Money.stepLL _ _ _ q558 (HeckeWeil.Money.stepLL _ _ _ q600 q634) :);
     have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q632 q643 (@HeckeWeil.Money.weakenEq q337 _ q477) :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q648 _ q646) q654
     (@HeckeWeil.Money.weakenEq q335 _ q476) :); have q671 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q669 (HeckeWeil.Money.payLeft _ _ _ q664 _ q670) (@HeckeWeil.Money.flipEq q20 _ q475) :); have q672 := (HeckeWeil.Money.stepLL _ _ _ q644
     (HeckeWeil.Money.stepLL _ _ _ q655 q671) :); have q686 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q682 q685 (@HeckeWeil.Money.flipEq q28 _ q473) :); have q711 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q694 q699 q487) (HeckeWeil.Money.payLt _ _ _ _ _ _ q705 q710 q486) :); have q712 := (HeckeWeil.Money.stepLT _ _ _ q672 (HeckeWeil.Money.stepLT _ _ _ q686 q711) :);
     have q736 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q717 _ q731) q735 q474 :); have q737 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q725 q727 q480) q736 :);
     have q738 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q719 q723 q481) q737 :); have q774 := (fun (q493 : q24 ≤ q342) => have q758 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q751
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q756 q757) q493 :); have q770 := (HeckeWeil.Money.stepLL _ _ _ q758 (HeckeWeil.Money.payLe _ _ _ _ _ _ q763 q769 q471) :); have q771 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q742 q747 q472) q770 :); have q772 := (HeckeWeil.Money.stepTL _ _ _ q712 (HeckeWeil.Money.stepLL _ _ _ q738 q771) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q635 q772) :) :);
     (HeckeWeil.Money.refuteLe _ _ q774 :) :); have q780 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q247 + HeckeWeil.Money.scale 2 q23) _ (@HeckeWeil.Money.payRight 2 q344 _ q254 q243 (@HeckeWeil.Money.payLeaf 2 2 q243)) :);
     have q781 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q243) _ (HeckeWeil.Money.payLeaf 2 2 q19) :); have q782 := (HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q247 + HeckeWeil.Money.scale 2 q23) _ q781 :);
     have q784 := (HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q247) _ (HeckeWeil.Money.payLeaf 0 2 q23) :); have q785 := (HeckeWeil.Money.payRight _ _ _ (q286 + HeckeWeil.Money.scale 4 q243) _ q784 :);
     have q786 := (HeckeWeil.Money.payRight _ _ _ (q286 + HeckeWeil.Money.scale 4 q243) _ (@HeckeWeil.Money.payLeft 2 _ _ q295 q247 (@HeckeWeil.Money.payLeaf 0 2 q247)) :); let q788 := (q286 + q344 :);
     let q789 := (HeckeWeil.Money.scale 2 q247 :); let q790 := (q789 + q295 :); have q791 := (HeckeWeil.Money.payScale 1 2 (q788 + q790) (q286 + HeckeWeil.Money.scale 4 q243 + q790) q243 (@HeckeWeil.Money.payLeft 2 _ _ _ q243
     (@HeckeWeil.Money.payRight 2 q344 _ q286 q243 (@HeckeWeil.Money.payLeaf 2 2 q243))) :); have q796 := (fun (q776 : q247 = q247) (q777 : q23 < q247) (q778 : q344 < q23) => have q783 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 2 _ _ _ q247 (@HeckeWeil.Money.payLeft 2 _ _ _ q247 (@HeckeWeil.Money.payLeaf 0 2 q247))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q780 q782) (HeckeWeil.Money.weakenEq _ _ q776) :);
     have q787 := (HeckeWeil.Money.stepLT _ _ _ q783 (HeckeWeil.Money.payLt _ _ _ _ _ _ q785 q786 q777) :); have q792 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q791 (@HeckeWeil.Money.payRight 1 q790 _ q788 q23
     (@HeckeWeil.Money.payRight 1 q295 q256 q789 q23 (HeckeWeil.Money.payLeaf 0 1 q23))) q778 :); have q795 := (fun (q779 : q254 < q23) => have q793 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q19
     (@HeckeWeil.Money.payLeft 2 _ q788 _ q19 (@HeckeWeil.Money.payLeft 2 q254 q286 q344 q19 (HeckeWeil.Money.payLeaf 2 2 q19)))) (@HeckeWeil.Money.payRight 1 _ _ _ q23 (@HeckeWeil.Money.payRight 1 q256 _ q789 q23
     (@HeckeWeil.Money.payLeaf 1 1 q23))) q779 :); have q794 := (HeckeWeil.Money.stepTT _ _ _ q787 (HeckeWeil.Money.stepTT _ _ _ q792 q793) :); (HeckeWeil.Money.crash _ q794 :) :); (HeckeWeil.Money.refuteLt _ _ q795 :) :); have q801 := (fun
     (q797 : 0 ≤ q19) => have q800 := (fun (q798 : q15 < 0) => have q799 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 99 0 q15) q798 :); (HeckeWeil.Money.absurdLt _ _ q799 q797 :) :);
     (HeckeWeil.Money.refuteLt _ _ q800 :) :); have q805 := (HeckeWeil.Money.Translate.r_le _ (Param.L q3) _ _ q804 (HeckeWeil.Money.NormLemma.tr _ _ _ q319 q320) :); have q806 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.DB.evenNN q1 2) (HeckeWeil.Money.Translate.yes _ _ q805 q4) :); have q808 := (HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.protectCut _ q801 q806) q807 :); have q809 := (HeckeWeil.Money.stepTL _ _ _ q154
     (HeckeWeil.Money.flipEq _ _ q159) :); have q810 := (HeckeWeil.Money.DB.logPosLe _ _ q809 (HeckeWeil.Money.weakenEq _ _ q159) :); have q818 := (fun (q13 : (¬q14 ≤ Param.L q3 ^ 2 :)) => have q331 := (HeckeWeil.Money.refuteLe _ _
     (HeckeWeil.Money.Translate.no _ _ q330 q13) :); have q812 := (HeckeWeil.Money.protectCut _ q456 (HeckeWeil.Money.protectCut _ q470) (HeckeWeil.Money.protectCut _ q775) (HeckeWeil.Money.protectCut _ q796)
     (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q106 2) HeckeWeil.Money.DB.onePos q117) q161 q808 q810 (HeckeWeil.Money.DB.rpLog _ _ _ q152 q153)
     (HeckeWeil.Money.DB.sqrtLog _ q806) (HeckeWeil.Money.protectCut _ q801 q806) (@HeckeWeil.Money.DB.logPosLe _ q26 (@exp_pos _) q125) q201 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
     (HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl) (HeckeWeil.Money.LogConst.splitLog 199 24 1 7 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (HeckeWeil.Money.Translate.yes _ _ q805 q4) q331 q807
     (@log_exp _) q811 (HeckeWeil.Money.DB.powLog q1 4) (HeckeWeil.Money.NormLemma.rr q247) (sqrt_nonneg q19) (HeckeWeil.Money.DB.powLog q19 2) :); have q813 := (HeckeWeil.Money.protectCut _ q318 (HeckeWeil.Money.DB.mulScale 99 0 q15)
     (HeckeWeil.Money.DB.mulScale 199 0 q242) (HeckeWeil.Money.NormLemma.rr q247) (HeckeWeil.Money.DB.rpLog _ _ _ q152 q153) q331 q160 q126 q812 :); have q814 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q23) _ q254 _ (@HeckeWeil.Money.Bridge.dyadic _ q19 q20 (@HeckeWeil.Money.Bridge.right q19) 1) (HeckeWeil.Money.DB.evenPos _ 2 q163) q813 :); have q815 := (HeckeWeil.Money.stepLL _ _ _ q226
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 q236 q814) :); have q816 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q208 q223) q815 :); have q817 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q63 q129)
     (HeckeWeil.Money.stepTL _ _ _ q203 q816) :); (HeckeWeil.Money.crash _ q817 :) :); have q819 := (le_imp_le_of_le_of_le (@add_le_add ℝ _ _ (@IsOrderedAddMonoid.toAddLeftMono ℝ _ _ instIsOrderedAddMonoid)
     (@covariant_swap_add_of_covariant_add ℝ _ _ (@IsOrderedAddMonoid.toAddLeftMono ℝ _ _ instIsOrderedAddMonoid)) _ _ _ _ (@le_refl ℝ _ _) q5) (@le_refl ℝ instPreorder (Param.L q3 ^ 2 :)) (Classical.byContradiction q818) :);
     (Eq.mpr (id q8) (Eq.mpr (id q10) (Eq.mpr (id q12) q819)) :)
   have q822 := @id (∀ (a : Param), a ∈ {x | x ∈ {x | q1 ^ 4 ≤ Param.L x} → x ∈ {x | x ∈ {x | ∑ q ∈ S, 2 * fee S q ≤ Param.L x} → x ∈ {x | ∑ q ∈ S, (2 * (Param.L x * √(Param.L x)) + 2 * fee S q) ≤ Param.L x ^ 2}}} :) q821
   exact mp_mem (@Tendsto.eventually _ ℝ _ _ _ _ Param.tendsto_L (@eventually_ge_atTop ℝ _ _)) (mp_mem q2 (@univ_mem' _ large _ q822)))


theorem wide (hS : Suitable E S) : ∀ᶠ u in large, Wide E S u := by
  classical
  filter_upwards [starter_exc E S, room S] with u hstart hroom
  intro p hp hlo hhi ι _ _ L _ hL Z hf hz
  -- Normal closure; then the unit; finally the pole.
  let F := starter E
  let K₀ := batch F L
  obtain ⟨U,hU⟩ := out_finset (cofinite_unram K₀)
  let T := insert p (S ∪ U)
  obtain ⟨K₁,_,_,θ,h₁,hθ,hu,ha,ht⟩ := theta K₀ T
  obtain ⟨K,_,_,b,h₂,hc,hfee,hb,htors,havoid⟩ :=
    pole E K₁ S T hS.good (insert 0 Z) (hf.insert 0) (by
      rintro z (rfl|h)
      · exact (Algebraic E).zero_mem
      · exact hz z h)
  have hpT : p ∈ T := Finset.mem_insert_self ..
  have hunram : Unram K p := (hc p hpT hp).unram <| (ht p hpT).1.unram <|
    batch_unram F L (hS.unram p hp) (fun i => (hL i).unram)
  have hexc : ∑ q ∈ S, diffLog K q ≤ u.L ^ 2 := by
    apply le_trans _ hroom
    apply Finset.sum_le_sum
    intro q hq
    have hqT : q ∈ T := by simp [T,hq]
    exact (hfee q hq).trans (add_le_add ((ht q hqT).1.cost.trans
      (batch_bound F L (hstart q hq) (fun i => (hL i).exc q hq))) le_rfl)
  have hfK : F ≤ K := (base_le F L).trans (h₁.trans h₂)
  have hlK (i) : L i ≤ K := (batch_le F L i).trans (h₁.trans h₂)
  have hD : grid u.D ≤ Defined E K :=
    let i : ι := Classical.ofNonempty
    (hL i).grid_le.trans (Defined.mono (hlK i))
  obtain ⟨b15,h15⟩ := exists_order 15 (by decide)
  -- One arena for the entire list.
  let B : Arena E u K :=
    { p := p
      p_good := hS.good p hp
      p_large := hlo
      p_small := hhi
      unram := hunram
      imag := ⟨⟨_,hfK (starter_I E)⟩,Subtype.ext Complex.I_sq⟩
      theta := ⟨θ,h₂ hθ⟩
      theta_unit := fun q v => by
        obtain ⟨e,rfl⟩ := padRes_surjective _ _ v
        exact hu q e
      theta_arch := fun v => by
        obtain ⟨g,hg⟩ := embC_surjective K v.toRatAlgHom
        exact le_of_eq_of_le (congrArg _ (AlgHom.congr_fun hg _).symm) (ha g)
      exc := S
      exc_good := hS.good
      exc_cost := hexc
      grid_le := hD
      iso := Grid.ofPair
      b15 := b15
      b15_mem := Defined.mono hfK (starter_grid E (grid_of_order h15))
      b15_order := h15
      action := action E Grid.ofPair
      action_inertia := fun q hq => action_eq E Grid.ofPair hD (hS.good q hq) }
  have avoid (z) (hz : z ∈ insert 0 Z) : B.Avoid (b+z) := by
    rintro q (rfl|⟨hq,h⟩)
    · exact havoid z hz _ hp (Or.inl hpT)
    · exact havoid z hz q hq (Or.inr h)
  refine ⟨K, inferInstance, inferInstance, B, b, rfl, ⟨fun _ => rfl, action_def E Grid.ofPair⟩,
    ⟨hb,htors, by simpa using avoid 0 (Set.mem_insert ..),
      fun z hz => avoid z (Set.mem_insert_of_mem _ hz)⟩,
    fun i => ⟨hlK i, (hL i).disc, ?_⟩⟩
  -- At involvement primes, both enlargements were calm.
  intro q hq hn
  have hs : q ∉ S := hq.1
  have hqU : q ∈ U := by
    by_contra h
    exact hn (Pads.unram_mono (batch_le F L i) (hU q h))
  have hqT : q ∈ T := by simp [T,hqU]
  refine ⟨(hc q hqT hs).opens (ht q hqT).2,
    (hc q hqT hs).cost.trans ((ht q hqT).1.cost.trans (batch_bound F L ?_ ?_))⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let qq2 := log (Nat.cast q.val)
     let qq5 : ℝ := (Nat.cast (Param.r u) ^ 100) ^ 110
     have qq6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq5) _ (HeckeWeil.Money.payLeaf 0 1 qq2)
     let qq7 := qq2 + qq5
     let qq8 := HeckeWeil.Money.scale 1 qq7
     let qq9 := qq8 + HeckeWeil.Money.scale 1 (log 1)
     have qq10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq2) _ (HeckeWeil.Money.payLeaf 0 1 qq5)
     have qq11 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq6) (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq10)
     have qq12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr qq7)
     have qq13 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq11 (@HeckeWeil.Money.payRight 1 qq9 _ _ qq7 (@HeckeWeil.Money.payLeft 1 qq8 _ _ qq7 (@HeckeWeil.Money.payLeaf 1 1 qq7))) qq12
     let qq14 := HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 0 qq5
     let qq15 := HeckeWeil.Money.scale 2 qq7
     let qq16 := qq15 + HeckeWeil.Money.scale 1 (log 1)
     have qq17 := HeckeWeil.Money.payRight _ _ _ qq15 _ (HeckeWeil.Money.payLeaf 1 1 (log 1))
     let qq18 := qq15 + HeckeWeil.Money.scale 2 (log 1)
     have qq19 := HeckeWeil.Money.payRight 1 qq16 qq18 qq14 (log 1) qq17
     have qq20 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (qq14 + qq16)) qq19 (HeckeWeil.Money.flipEq _ _ log_one)
     have qq21 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u))
     have qq22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq21 (HeckeWeil.Money.NormLemma.qp_nat 99)
     have qq23 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u)) 99
     have qq24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) (HeckeWeil.Money.NormLemma.tr _ _ _ qq22 qq23)
     have qq25 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq24 (HeckeWeil.Money.NormLemma.qp_nat 109)
     have qq26 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast (Param.r u) ^ 100) 109
     have qq27 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 110)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 110)
       (HeckeWeil.Money.NormLemma.tr _ _ _ qq25 qq26)
     have qq28 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq2) qq27
     have qq29 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq28
     have qq31 := HeckeWeil.Money.payLeft 1 qq8 qq15 (HeckeWeil.Money.scale 2 (log 1)) qq7 (HeckeWeil.Money.payLeaf 1 1 qq7)
     let qq32 := qq8 + HeckeWeil.Money.scale 2 (log 1)
     have qq33 := HeckeWeil.Money.payRight 1 qq32 qq18 qq14 qq7 qq31
     have qq35 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq36 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
     have qq37 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) qq36
     have qq38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) qq37
     have qq39 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq21 qq38) (Param.r_eq u)
     have qq40 := HeckeWeil.Money.stepTL _ _ _ qq35 (HeckeWeil.Money.flipEq _ _ qq39)
     have qq41 := HeckeWeil.Money.DB.evenPos _ 110 (HeckeWeil.Money.DB.evenPos _ 100 qq40)
     have qq42 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (qq14 + qq32)) (@HeckeWeil.Money.payLeft 1 qq14 _ qq32 qq5 (@HeckeWeil.Money.payRight 1 _ _ _ qq5 (HeckeWeil.Money.payLeaf 0 1 qq5))) qq41
     have qq43 := HeckeWeil.Money.Translate.n_lt _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast q.val))
     have qq44 := Nat.Prime.one_lt (@Subtype.property ℕ (fun p => Nat.Prime p) q)
     have qq45 := HeckeWeil.Money.DB.logPosLt _ _ HeckeWeil.Money.DB.onePos (HeckeWeil.Money.Translate.yes _ _ qq43 qq44)
     have qq46 := HeckeWeil.Money.payRight _ _ _ qq8 _ (HeckeWeil.Money.payLeaf 1 1 (log 1))
     have qq47 := HeckeWeil.Money.payRight 1 qq9 qq32 (HeckeWeil.Money.scale 0 qq2 + HeckeWeil.Money.scale 1 qq5) (log 1) qq46
     have qq48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq5) _ (HeckeWeil.Money.payLeaf 0 1 qq2)
     have qq49 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq47 (HeckeWeil.Money.payLeft _ _ _ qq9 _ qq48) qq45
     have qq52 := fun (qq4 : ¬0 ≤ qq2 + Param.P u ^ 110) => have qq30 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq29 qq4) :); have qq34 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq33 (HeckeWeil.Money.payZero 1
       (qq14 + qq32)) qq30 :); have qq50 := (HeckeWeil.Money.stepTT _ _ _ qq34 (HeckeWeil.Money.stepTT _ _ _ qq42 qq49) :); have qq51 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq13 qq20) qq50 :);
       (HeckeWeil.Money.crash _ qq51 :)
     exact fun (qq1 : Pad q) => have qq3 := (@congrArg _ Prop _ _ (fun _a => _a ≤ qq2 + Param.P u ^ 110) (@Iff.mp _ _ (@Pads.unram_iff pads _ (@instNumberFieldSubtypeComplexMemAmbStarter E) q) (@Suitable.unram E S hS q hs) qq1) :);
       (id (Eq.mpr (id qq3) (Classical.byContradiction qq52)) :))
  · exact fun j e => (Pads.localDiff_bound ..).trans (add_le_add le_rfl (hL j).logdeg)

end OAI.NumberTheory.ShaFiniteness.Spec
